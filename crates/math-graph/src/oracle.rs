//! Naive reference forms: the forever-oracle. Reachability via
//! Warshall's transitive-closure algorithm over an adjacency *matrix*
//! — a fundamentally different formulation than BFS over CSR (no
//! offsets, no queue, dynamic programming over intermediate vertices
//! with reflexive closure). A CSR construction bug or a BFS queue bug
//! cannot mirror into this formulation. Do not optimize this module;
//! do not delete it.

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;

/// The adjacency matrix of an edge list over `n` vertices.
#[must_use]
// matrix indexing IS the algorithm; endpoints are validated by the
// caller before entry
#[allow(clippy::indexing_slicing)]
pub fn naive_matrix(n: usize, edges: &[(usize, usize)]) -> Vec<bool> {
    let mut m = vec![false; n * n];
    for &(from, to) in edges {
        if from < n && to < n {
            m[from * n + to] = true;
        }
    }
    m
}

/// Warshall's transitive closure over the adjacency matrix, with the
/// reflexive closure applied (`from == to` is reachable through the
/// empty path, matching [`crate::CsrGraph::reachable`]). Out-of-range
/// endpoints return `false`, matching the CSR's range contract.
#[must_use]
// matrix indexing IS the algorithm; endpoints are range-checked at
// the top of this function
#[allow(clippy::indexing_slicing)]
pub fn naive_reachable(n: usize, edges: &[(usize, usize)], from: usize, to: usize) -> bool {
    if from >= n || to >= n {
        return false;
    }
    let mut m = naive_matrix(n, edges);
    // reflexive closure first: every vertex reaches itself
    for i in 0..n {
        m[i * n + i] = true;
    }
    // Warshall: for each intermediate k, close i -> k -> j
    for k in 0..n {
        for i in 0..n {
            if m[i * n + k] {
                for j in 0..n {
                    if m[k * n + j] {
                        m[i * n + j] = true;
                    }
                }
            }
        }
    }
    m[from * n + to]
}
