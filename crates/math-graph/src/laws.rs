//! The law harnesses: the reachability algebra as executable tests.
//! `property-test` tier (ADR-0026). Instance tests call these with
//! generated graphs; an instance whose harness is not called is an
//! instance that does not exist.
//!
//! indexing/unwrap are allowed in this module: the fixtures are
//! shape-checked builders and the proptest asserts are the failure
//! signal.

extern crate alloc;

use crate::oracle::naive_reachable;
use crate::{CsrGraph, Edge};
use alloc::vec::Vec;
use proptest::prelude::*;

#[allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation
)]
fn generated_graph(n: usize, raw: &[(usize, usize)]) -> CsrGraph {
    let edges: Vec<Edge> = raw
        .iter()
        .copied()
        .filter(|&(f, t)| f < n && t < n)
        .map(|(f, t)| Edge::new(f, t))
        .collect();
    CsrGraph::from_edges(n, &edges).expect("filtered edges in range")
}

/// Reflexivity: every vertex reaches itself (the empty path), over
/// generated graphs.
pub fn reachability_is_reflexive() {
    proptest!(|(n in 1usize..12usize, raw in proptest::collection::vec((0usize..12usize, 0usize..12usize), 0..24))| {
        let graph = generated_graph(n, &raw);
        for v in 0..n {
            prop_assert!(graph.reachable(v, v), "reflexive at {v}");
        }
    });
}

/// Transitivity: `a → b` and `b → c` imply `a → c`, over generated
/// graphs and vertex triples.
pub fn reachability_is_transitive() {
    proptest!(|(n in 1usize..10usize, raw in proptest::collection::vec((0usize..10usize, 0usize..10usize), 0..20))| {
        let graph = generated_graph(n, &raw);
        for a in 0..n {
            for b in 0..n {
                if graph.reachable(a, b) {
                    for c in 0..n {
                        if graph.reachable(b, c) {
                            prop_assert!(graph.reachable(a, c), "transitivity: {}->{}->{}", a, b, c);
                        }
                    }
                }
            }
        }
    });
}

/// Agreement with the Warshall oracle on every vertex pair of
/// generated graphs (duplicates and self-loops included).
pub fn reachability_matches_warshall_oracle() {
    proptest!(|(n in 1usize..10usize, raw in proptest::collection::vec((0usize..10usize, 0usize..10usize), 0..20))| {
        let graph = generated_graph(n, &raw);
        for a in 0..n {
            for b in 0..n {
                prop_assert_eq!(
                    graph.reachable(a, b),
                    naive_reachable(n, &raw, a, b),
                    "BFS vs Warshall mismatch"
                );
            }
        }
    });
}

/// BFS order visits each vertex at most once, and every visited
/// vertex is reachable from the start.
pub fn bfs_order_is_sound() {
    proptest!(|(n in 1usize..10usize, raw in proptest::collection::vec((0usize..10usize, 0usize..10usize), 0..20))| {
        let graph = generated_graph(n, &raw);
        let order = graph.bfs_order(0);
        let mut seen = Vec::new();
        for &v in &order {
            prop_assert!(!seen.contains(&v), "duplicate visit {v}");
            seen.push(v);
        }
        for &v in &order {
            prop_assert!(graph.reachable(0, v), "bfs visited unreachable {v}");
        }
    });
}
