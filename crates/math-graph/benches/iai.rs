//! Deterministic counter benchmarks (ADR-0022).
#![allow(missing_docs)]
#![allow(clippy::unwrap_used, clippy::expect_used)]

use iai_callgrind::{black_box, library_benchmark, library_benchmark_group, main};
use math_graph::CsrGraph;

/// A 64-vertex path-plus-chords graph, built by iterator chain.
fn graph() -> CsrGraph {
    let mut edges: Vec<math_graph::Edge> = Vec::new();
    for v in 0..63usize {
        edges.push(math_graph::Edge::new(v, v + 1));
    }
    for v in (0..64usize).step_by(8) {
        edges.push(math_graph::Edge::new(v, 63));
    }
    CsrGraph::from_edges(64, &edges).expect("edges in range")
}

#[library_benchmark]
#[benches::fixed(graph())]
fn bench_reachability_far(g: CsrGraph) -> bool {
    black_box(g.reachable(black_box(0), black_box(63)))
}

library_benchmark_group!(
    name = bench_graph;
    benchmarks = bench_reachability_far
);
main!(library_benchmark_groups = bench_graph);
