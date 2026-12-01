//! Differential properties registered through the law harnesses.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_graph::laws;
use math_graph::{CsrGraph, GraphError};

#[test]
fn law_reachability_algebra() {
    // reflexive + transitive + warshall agreement + bfs soundness,
    // all over generated graphs
    laws::reachability_is_reflexive();
    laws::reachability_is_transitive();
    laws::reachability_matches_warshall_oracle();
    laws::bfs_order_is_sound();
}

/// The documented failure modes: n=0, out-of-range endpoints (both
/// first- and second-position), and the Display strings naming them.
#[test]
fn construction_failure_modes() {
    use math_graph::GraphError;

    // n == 0
    assert_eq!(CsrGraph::from_edges(0, &[]), Err(GraphError::Empty));
    assert_eq!(
        CsrGraph::from_edges(0, &[math_graph::Edge::new(0, 0)]),
        Err(GraphError::Empty)
    );
    // first-position out of range: named with the edge index
    let edges = [
        math_graph::Edge::new(0, 1),
        math_graph::Edge::new(5, 0), // 5 >= n(2)
    ];
    assert_eq!(
        CsrGraph::from_edges(2, &edges),
        Err(GraphError::OutOfRange {
            index: 1,
            vertex: 5,
            n: 2
        })
    );
    // second-position out of range
    let edges = [math_graph::Edge::new(0, 7)];
    assert_eq!(
        CsrGraph::from_edges(2, &edges),
        Err(GraphError::OutOfRange {
            index: 0,
            vertex: 7,
            n: 2
        })
    );
    // Display names the edge index and the offending vertex
    let err = CsrGraph::from_edges(2, &edges).expect_err("out of range");
    let rendered = err.to_string();
    assert!(
        rendered.contains("edge 0") && rendered.contains("vertex 7"),
        "{rendered}"
    );
    let empty = math_graph::GraphError::Empty;
    assert!(empty.to_string().contains("at least one vertex"));

    // reachable/bfs_order refuse out-of-range ids (the range contract)
    let g = CsrGraph::from_edges(2, &edges).expect_err("still out of range");
    let _ = g; // from_edges refused; build a tiny valid graph instead
    let ok = CsrGraph::from_edges(2, &[math_graph::Edge::new(0, 1)]).expect("ok");
    assert!(!ok.reachable(5, 0), "out-of-range from");
    assert!(!ok.reachable(0, 5), "out-of-range to");
    assert!(ok.bfs_order(5).is_empty(), "out-of-range bfs");
    assert_eq!(ok.out_degree(1), 0);
    assert_eq!(ok.edge_count(), 1);
    assert!(!ok.is_empty());
}
