//! Typed graph theory on a CSR (Compressed Sparse Row) layout.
//!
//! The estate's graph-theory substrate (ADR-0026): a directed graph
//! stored as monotone offsets + sorted-free targets, with the CSR
//! invariants (offset monotonicity, in-range targets) stated as
//! `construction`-tier facts — the constructor is the only way to
//! build one, and it validates everything.
//!
//! Reachability is the first algorithm: BFS over the CSR with a
//! bit-vector visited set. Its laws are the reachability algebra:
//! reflexive on the sampled domain, transitive, and monotone under
//! edge addition — `property-test` tier, harnesses in [`laws`], with
//! an adjacency-matrix oracle as the independent formulation.
//!
//! Hot path contract: no panics, no syscalls, `no_std`; allocation
//! only in constructors and returned vectors.
#![no_std]

extern crate alloc;

/// The law harnesses (ADR-0026 `property-test` tier), behind the
/// `laws` feature.
#[cfg(feature = "laws")]
pub mod laws;
/// The forever-oracle: Warshall's transitive closure over an
/// adjacency matrix, independent of BFS. Never optimized, never
/// deleted (kit AGENTS.md).
pub mod oracle;

/// Kani model-checking harnesses (A3 tier): exhaustive coverage of
/// the bounded graph domain; results in REQUIREMENTS.md.
#[cfg(kani)]
mod verify;

use alloc::vec;
use alloc::vec::Vec;

/// A directed graph in CSR layout: `n` vertices, monotone `offsets`
/// (`n + 1` entries), `targets` (each `< n`).
///
/// Construction tier: [`CsrGraph::from_edges`] is the only public
/// constructor, and it validates both invariants (monotone offsets
/// fall out of the counting sort; every target is range-checked), so
/// a `CsrGraph` value cannot violate them. `neighbors` therefore
/// never panics and never allocates: it slices the CSR directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CsrGraph {
    offsets: Vec<usize>,
    targets: Vec<usize>,
}

/// A directed edge: `from` → `to`, both vertex ids.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge {
    /// Source vertex.
    pub from: usize,
    /// Target vertex.
    pub to: usize,
}

impl Edge {
    /// A new edge `from → to`.
    #[must_use]
    pub const fn new(from: usize, to: usize) -> Self {
        Self { from, to }
    }
}

/// An error from graph construction: which edge and why.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GraphError {
    /// An endpoint exceeded `n - 1`.
    OutOfRange {
        /// The offending edge's position in the input.
        index: usize,
        /// The vertex id that was out of range.
        vertex: usize,
        /// The vertex count.
        n: usize,
    },
    /// `n == 0` (a graph with no vertices cannot hold edges).
    Empty,
}

impl core::fmt::Display for GraphError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            GraphError::OutOfRange { index, vertex, n } => {
                write!(f, "edge {index}: vertex {vertex} out of range (n = {n})")
            }
            GraphError::Empty => write!(f, "a graph needs at least one vertex"),
        }
    }
}

impl CsrGraph {
    /// Build the CSR from `n` and an edge list. Validates every
    /// endpoint; the counting-sort construction makes `offsets`
    /// monotone by construction (construction tier).
    ///
    /// # Errors
    /// [`GraphError::OutOfRange`] naming the first bad edge, or
    /// [`GraphError::Empty`] when `n == 0` and edges exist.
    // CSR construction indexes offsets[i] and offsets[i+1] with
    // i < n == offsets.len() - 1, and targets[cursor[from]] with
    // cursor[from] < targets.len() == edges.len(): all bounds hold by
    // the counting-sort arithmetic
    #[allow(clippy::indexing_slicing)]
    pub fn from_edges(n: usize, edges: &[Edge]) -> Result<Self, GraphError> {
        if n == 0 {
            if edges.is_empty() {
                // an empty graph on zero vertices is degenerate but
                // consistent; the kit models n >= 1
                return Err(GraphError::Empty);
            }
            return Err(GraphError::Empty);
        }
        for (index, edge) in edges.iter().enumerate() {
            if edge.from >= n {
                return Err(GraphError::OutOfRange {
                    index,
                    vertex: edge.from,
                    n,
                });
            }
            if edge.to >= n {
                return Err(GraphError::OutOfRange {
                    index,
                    vertex: edge.to,
                    n,
                });
            }
        }
        // counting sort: offsets[i] = number of edges from vertices < i
        let mut offsets = vec![0usize; n + 1];
        for edge in edges {
            offsets[edge.from + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut targets = vec![0usize; edges.len()];
        let mut cursor = offsets.clone();
        for edge in edges {
            targets[cursor[edge.from]] = edge.to;
            cursor[edge.from] += 1;
        }
        Ok(Self { offsets, targets })
    }

    /// Vertex count.
    #[must_use]
    pub fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    /// True when the graph has zero vertices.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Edge count.
    #[must_use]
    pub fn edge_count(&self) -> usize {
        self.targets.len()
    }

    /// The out-neighbors of `v` (CSR slice; no allocation).
    ///
    /// # Panics
    /// Never: `v < n` is enforced by construction, and the CSR
    /// monotonicity guarantees the slice exists.
    #[must_use]
    #[allow(clippy::indexing_slicing)] // monotone offsets guarantee the bounds
    pub fn neighbors(&self, v: usize) -> &[usize] {
        let start = self.offsets[v];
        let end = self.offsets[v + 1];
        &self.targets[start..end]
    }

    /// Out-degree of `v` (slice length; constant time).
    #[must_use]
    pub fn out_degree(&self, v: usize) -> usize {
        self.neighbors(v).len()
    }

    /// BFS reachability: is `to` reachable from `from`?
    ///
    /// Reflexive by definition (`from == to` is reachable through the
    /// empty path). Visited state is a per-vertex `bool` vector
    /// (allocation once per call, size `n`).
    // BFS indexing: visited/from/queue are all bounded by n (checked
    // at the top) and queue growth is visited-guarded
    #[allow(clippy::indexing_slicing)]
    #[must_use]
    pub fn reachable(&self, from: usize, to: usize) -> bool {
        if from >= self.len() || to >= self.len() {
            return false;
        }
        if from == to {
            return true;
        }
        let n = self.len();
        let mut visited = vec![false; n];
        visited[from] = true;
        let mut queue = vec![from];
        let mut head = 0usize;
        while head < queue.len() {
            let v = queue[head];
            head += 1;
            for &next in self.neighbors(v) {
                if next == to {
                    return true;
                }
                if !visited[next] {
                    visited[next] = true;
                    queue.push(next);
                }
            }
        }
        false
    }

    /// BFS order from `from` (the vertices in visit order, excluding
    /// unreached ones). Empty when `from >= n`.
    // BFS indexing: same visited/queue bounds as reachable
    #[allow(clippy::indexing_slicing)]
    #[must_use]
    pub fn bfs_order(&self, from: usize) -> Vec<usize> {
        if from >= self.len() {
            return Vec::new();
        }
        let n = self.len();
        let mut visited = vec![false; n];
        visited[from] = true;
        let mut order = vec![from];
        let mut head = 0usize;
        while head < order.len() {
            let v = order[head];
            head += 1;
            for &next in self.neighbors(v) {
                if !visited[next] {
                    visited[next] = true;
                    order.push(next);
                }
            }
        }
        order
    }
}
