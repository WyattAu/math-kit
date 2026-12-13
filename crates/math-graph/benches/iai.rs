//! Deterministic counter benchmarks (ADR-0022).
//!
//! Baseline (2026-12-13, iai-callgrind 0.16.1): CSR `from_edges` = 3825 Ir,
//! `neighbors` lookup = 120 Ir, reachability = 1161 Ir. Soft gate: +10% Ir is
//! a regression to review.
#![allow(missing_docs)]
#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::hint::black_box;

use iai_callgrind::{library_benchmark, library_benchmark_group, main};
use math_graph::{CsrGraph, Edge};

/// A 64-vertex path-plus-chords edge list, built by iterator chain.
fn edges() -> Vec<Edge> {
    let mut edges: Vec<Edge> = Vec::new();
    for v in 0..63usize {
        edges.push(Edge::new(v, v + 1));
    }
    for v in (0..64usize).step_by(8) {
        edges.push(Edge::new(v, 63));
    }
    edges
}

/// The edge list built into its CSR form.
fn graph() -> CsrGraph {
    CsrGraph::from_edges(64, &edges()).expect("edges in range")
}

#[library_benchmark]
#[benches::multiple(edges())]
fn bench_csr_from_edges(e: Vec<Edge>) -> CsrGraph {
    CsrGraph::from_edges(64, black_box(&e)).expect("edges in range")
}

#[library_benchmark]
#[benches::multiple(graph())]
fn bench_neighbors_lookup(g: CsrGraph) -> usize {
    g.neighbors(black_box(0)).len()
}

#[library_benchmark]
#[benches::multiple(graph())]
fn bench_reachability_far(g: CsrGraph) -> bool {
    black_box(g.reachable(black_box(0), black_box(63)))
}

library_benchmark_group!(
    name = bench_graph;
    benchmarks = bench_csr_from_edges, bench_neighbors_lookup, bench_reachability_far
);
main!(library_benchmark_groups = bench_graph);
