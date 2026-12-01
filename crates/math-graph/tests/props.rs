//! Differential properties registered through the law harnesses.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_graph::laws;

#[test]
fn law_reachability_algebra() {
    // reflexive + transitive + warshall agreement + bfs soundness,
    // all over generated graphs
    laws::reachability_is_reflexive();
    laws::reachability_is_transitive();
    laws::reachability_matches_warshall_oracle();
    laws::bfs_order_is_sound();
}
