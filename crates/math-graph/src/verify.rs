//! Kani verification harnesses (A3 proof tier, model checking).
//!
//! The crate's CSR CONSTRUCTION contract is checked EXHAUSTIVELY
//! over the complete bounded graph domain — every 2-vertex graph
//! with up to 2 edges (selector-encoded, concrete per path) for the
//! invariants, and full-domain symbolic `u8` endpoints for the
//! refusal contract — not just the samples property tests draw.
//! Run with `cargo kani -Z unstable-options --ignore-global-asm`
//! from the crate directory; results are recorded in REQUIREMENTS.md.
//!
//! Properties:
//! - P1 CSR construction invariants over the full bounded edge
//!   domain: row lengths consistent (out-degrees sum to the edge
//!   count) and every target index < n. The crate deliberately
//!   stores targets unsorted within rows (multi-edges allowed), so
//!   there is no intra-row ordering claim. (That the CSR stores
//!   exactly the given targets is subsumed end-to-end by the
//!   differential property tier: the oracle answers from the RAW
//!   edge list.)
//! - P3 construction refusal: out-of-range endpoints refused with
//!   the exact first-offender error naming the edge index and the
//!   bad vertex (in the crate's check order — `from` first), and
//!   `n == 0` refused with `Empty`.
//!
//! NOT CLAIMED at this tier (retired after repeated
//! non-convergence; full story in REQUIREMENTS.md): the
//! reachability contract — the BFS-vs-Warshall differential and
//! the query-helper totality harnesses symexed 3.15M SSA steps
//! (~700 s) INVARIANTLY across every encoding tried (symbolic
//! endpoints and queries, concrete n, selector-encoded complete
//! domains, 1 and 2 edges): the BFS and Warshall closures over
//! heap Vecs are pathological for CBMC's symex here. The
//! reachability contract stays with the property tier
//! (`tests/props.rs`, differential sampling) and the Lean tier
//! (math-kit-proofs: reachability algebra).
//!
//! Bounds (recorded in REQUIREMENTS.md): exactly n = 2 vertices (a
//! symbolic n makes every CSR Vec a symbolic-size malloc that
//! symex cannot converge on), up to 2 edges (refusal: 2 edges with
//! full-domain `u8` endpoints; invariants: the complete selector
//! domain), unwind 8 (largest real trip counts: rows of ≤ 2,
//! 2-iteration loops). The kani toolchain (nightly 1.93) requires
//! `generator` <= 0.8.11 in the dev-dep tree (iai-callgrind) and
//! `--ignore-global-asm`; neither touches the verified code.
//! Verified with cargo-kani 0.67.0 on 2026-12-03/04.
//!
#![allow(dead_code)]

use crate::{CsrGraph, Edge, GraphError};
use alloc::vec::Vec;

/// Edges per bounded graph (see the header bounds note).
const EDGES: usize = 2;
/// All possible (from, to) pairs over a 2-vertex graph.
const PAIRS: [(u8, u8); 4] = [(0, 1), (1, 0), (0, 0), (1, 1)];

/// A bounded graph over the COMPLETE finite domain: n = 2 fixed,
/// E edges each picked by a selector over all 4 possible (from, to)
/// pairs — concrete per path, covering every E-edge 2-vertex graph
/// (multi-edges included). Returns the edge list so differential
/// harnesses can hand the oracle the same edges the graph was built
/// from.
fn concrete_domain_graph<const E: usize>() -> (usize, Vec<Edge>, CsrGraph) {
    let n: usize = 2;
    let mut edges: Vec<Edge> = Vec::new();
    for _ in 0..E {
        let s: usize = kani::any();
        kani::assume(s < 4);
        let (f, t) = PAIRS[s];
        edges.push(Edge::new(usize::from(f), usize::from(t)));
    }
    let graph = CsrGraph::from_edges(n, &edges)
        .expect("selector edges are in range by construction");
    (n, edges, graph)
}

/// P1: CSR construction invariants hold for every bounded graph —
/// construction succeeds, the graph reports `n` vertices and the
/// full edge count, out-degrees sum to the edge count (row lengths
/// consistent with the column indices), and every target is < n.
#[kani::proof]
#[kani::unwind(8)]
fn csr_construction_invariants_hold() {
    let (n, _edges, g) = concrete_domain_graph::<EDGES>();
    assert_eq!(g.len(), n, "the graph must report its vertex count");
    assert!(!g.is_empty(), "n >= 1 by construction");
    assert_eq!(g.edge_count(), EDGES, "every edge must be stored");
    let mut total_degree = 0usize;
    for v in 0..n {
        let row = g.neighbors(v);
        total_degree += row.len();
        for &target in row {
            assert!(
                target < n,
                "every stored target must be an in-range vertex"
            );
        }
    }
    assert_eq!(
        total_degree,
        g.edge_count(),
        "row lengths must sum to the edge count"
    );
    // (CSR-stores-exactly-the-given-targets is not asserted here
    // directly — a sort-based multiset check drags slice::sort's
    // machinery into symex — it is subsumed end-to-end by P2: the
    // oracle answers from the RAW edge list, so a CSR that dropped
    // or duplicated an edge would break BFS ≡ Warshall for some
    // query pair.)
}

/// P3: construction validates every edge — the first out-of-range
/// endpoint is refused with an `OutOfRange` error naming exactly that
/// edge's index and vertex (n fixed at 2: a symbolic n makes the
/// first-offender search symbolic-indexed and the formula stall in
/// propositional reduction; the n = 1 subcase is a strict weakening),
/// and `n == 0` is refused with `Empty` (concrete call). Endpoints
/// are full-domain symbolic (`u8`), deliberately NOT assumed in
/// range — validation only COMPARES endpoints, so raw symbolic
/// values converge here (unlike the query paths, which index with
/// them).
#[kani::proof]
#[kani::unwind(8)]
fn construction_refuses_bad_edges_exactly() {
    assert!(
        matches!(CsrGraph::from_edges(0, &[]), Err(GraphError::Empty)),
        "n == 0 must be refused as Empty"
    );
    const N: usize = 2;
    let mut raw: [(u8, u8); EDGES] = [(0, 0); EDGES];
    for (from, to) in raw.iter_mut() {
        *from = kani::any();
        *to = kani::any();
    }
    let edges: Vec<Edge> = raw
        .iter()
        .map(|(f, t)| Edge::new(usize::from(*f), usize::from(*t)))
        .collect();
    // expected: the FIRST edge with an out-of-range endpoint, named
    // in the crate's check order — `from` first, then `to` (an edge
    // with BOTH endpoints out of range names `from`; a max(from, to)
    // model diverges exactly there — that was the harness bug the
    // failed run exposed)
    let mut expected = None;
    for (index, edge) in edges.iter().enumerate() {
        if edge.from >= N {
            expected = Some((index, edge.from));
            break;
        }
        if edge.to >= N {
            expected = Some((index, edge.to));
            break;
        }
    }
    match (CsrGraph::from_edges(N, &edges), expected) {
        (Ok(g), None) => {
            assert_eq!(g.len(), N, "in-range edges must construct");
        }
        (Err(GraphError::OutOfRange { index, vertex, .. }), Some((i, v))) => {
            assert_eq!(index, i, "the error must name the FIRST bad edge");
            assert_eq!(vertex, v, "the error must name the bad endpoint");
        }
        (got, want) => unreachable!(
            "construction must accept all-in-range lists and name the \
             first offender otherwise (got {got:?}, want {want:?})"
        ),
    }
}

