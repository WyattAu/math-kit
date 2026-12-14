//! Allocation budgets for the CSR hot paths (measurement standard MS-4,
//! audit 2026-12-09 wave 2).
//!
//! Installs alloc-kit's counting allocator and enforces committed
//! ceilings for the two halves of the graph contract: construction
//! (`from_edges`, the counting sort's working buffers) and lookup
//! (`neighbors`/`out_degree`, which slice the CSR directly and must
//! never allocate).
//!
//! Native-only: reads tests/alloc.budget from disk, and the plain
//! wasmtime runner preopens no directories.

#![cfg(not(target_family = "wasm"))]
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use alloc_kit::{load_budget_file, reset, snapshot, Budget};
use math_graph::{CsrGraph, Edge};

#[global_allocator]
static TRACKING: alloc_kit::Tracking = alloc_kit::Tracking;

/// Vertices in the measured graph.
const VERTICES: usize = 64;
/// Edges in the measured graph.
const EDGES: usize = 256;

fn budget(name: &str) -> Budget {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/alloc.budget");
    load_budget_file(&path)
        .expect("tests/alloc.budget parses")
        .into_iter()
        .find_map(|(n, b)| (n == name).then_some(b))
        .expect("budget entry exists")
}

#[test]
fn csr_build_and_lookup_alloc_budget() {
    // Deterministic edge list, allocated before the measured windows.
    let edges: Vec<Edge> = (0..EDGES)
        .map(|i| Edge::new(i % VERTICES, (i * 7 + 3) % VERTICES))
        .collect();

    reset();
    let graph = CsrGraph::from_edges(VERTICES, &edges).expect("endpoints are in range");
    let build = snapshot();
    println!(
        "MEASURED csr-build: allocs={} live_bytes={}",
        build.total_allocs, build.live_bytes
    );
    budget("csr-build")
        .check("csr-build", build)
        .expect("csr-build within budget");

    reset();
    let mut degrees = 0_usize;
    for v in 0..VERTICES {
        degrees += graph.out_degree(v);
        std::hint::black_box(graph.neighbors(v));
    }
    let lookup = snapshot();
    println!(
        "MEASURED csr-lookup: allocs={} live_bytes={} degrees={degrees}",
        lookup.total_allocs, lookup.live_bytes
    );
    budget("csr-lookup")
        .check("csr-lookup", lookup)
        .expect("csr-lookup within budget");
}
