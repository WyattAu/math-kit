# REQUIREMENTS.md — math-graph

Proof tiers for the CSR graph crate. Claims live at named tiers
(ADR-0026); this file lists the evidence per tier (A3 acceptance).

## Property tier (property tests, `tests/props.rs`)

`law_reachability_algebra`: sampled over random graphs in CI
(`rust-kit` quality job) — reflexive/transitive reachability algebra
against the forever-oracle (`src/oracle.rs`, never deleted).
`construction_failure_modes`: out-of-range endpoints, `n == 0`,
error naming.

## Lean tier (math-kit-proofs v0.1.0, repo `proofs/` package)

The reachability algebra — reflexivity/transitivity of the closure —
is Lean-proved there (landed with math-cat's A3 wave). The model-
checking tier below pins the concrete CSR machinery; the two tiers
are complementary.

## Model-checking tier (kani, `src/verify.rs`)

Exhaustive over the complete bounded construction domain. Scope and
encoding (tuned after repeated OOM stalls, SAT timeouts, and one
glibc heap abort — recorded below): exactly n = 2 vertices, edges
selector-encoded over ALL 4 possible (from, to) pairs (concrete per
path, multi-edges included), invariants at 2 edges (the complete
16-graph domain), refusal at 2 edges with full-domain symbolic `u8`
endpoints (validation only compares endpoints, so raw symbolic
values converge there), unwind 8 per harness.

Two solvability walls proved load-bearing (see the verify.rs header):

1. **Symbolic `n`** makes every CSR `Vec` a symbolic-size malloc —
   symex never converges; `n` is pinned concrete at 2 (the n = 1
   subcase is a strict weakening, sampled by the property tier).
2. **Symbolic indices** (`visited[next]`, slice bounds from symbolic
   endpoints, `seen[order[i]]`) explode SSA past 3M steps even at ONE
   symbolic edge (~700 s symex, invariant across every encoding
   tried — symbolic endpoints/queries, concrete n, selector domains,
   1 and 2 edges). Queries and edges are therefore selector-encoded
   (complete finite domains, concrete per path); refusal keeps raw
   symbolic endpoints because validation compares without indexing.

One failed check during bring-up was a harness bug (the expected
first-offender model used `max(from, to)`; the crate checks `from`
first and names it when both endpoints are out of range) — fixed and
re-verified; not a crate violation.

Verified with cargo-kani 0.67.0 on 2026-12-03/04; rerun via
`cargo kani -Z unstable-options --ignore-global-asm --harness <name>`
per harness from the crate directory (the full-suite invocation
orders `query` first and stalls the whole run — per-harness is the
supported shape).

| ID | Property | Harness | Result |
|---|---|---|---|
| P1 | CSR construction invariants on every 2-edge 2-vertex graph (complete 16-graph selector domain): `len`/`edge_count` exact, out-degrees sum to the edge count, every stored target < n | `csr_construction_invariants_hold` | VERIFIED (752 checks, 0 failed) |
| P3 | Refusal contract: `n == 0` → `Empty`; the FIRST out-of-range endpoint refused as `OutOfRange` naming exactly that edge's index and the bad vertex in the crate's check order (`from` first) — full-domain symbolic `u8` endpoints | `construction_refuses_bad_edges_exactly` | VERIFIED (812 checks, 0 failed) |
| P2 | Reachability contract (BFS ≡ Warshall oracle, query totality): NOT CLAIMED at the kani tier — retired after non-convergence (see the second wall above); carried by the property tier and the Lean reachability algebra | — | NOT CLAIMED (CBMC symex wall, see scope note) |

1564 checks total, 0 failed.

**Scope note (why P2 is not claimed):** the reachability harnesses
(BFS differential against `oracle::naive_reachable`, and
`bfs_order`/`reachable` totality) symex ~3.15M SSA steps (~700 s)
independently of the domain encoding — the BFS queue and the Warshall
closure over heap `Vec`s make every array update symbolically
indexed somewhere in the call tree, and CBMC's symex cost per step
collapses (~4k steps/s) on that shape. Six formulations were tried:
symbolic endpoints/queries at n ≤ 2, concrete `n`, selector-encoded
complete domains at 2 and 1 edges. This is a CBMC limitation, not a
crate defect; the retired harness bodies are preserved in git
history and summarized in the verify.rs header. The property tier
samples the differential over larger graphs in CI, and the Lean tier
proves the algebra structurally.

## Lean tier

Claimed in `proofs/` (math-kit-proofs v0.1.0): reachability algebra
(reflexivity/transitivity of the closure). The kani tier pins the
concrete construction machinery exhaustively; the two tiers are
complementary, not redundant.

## Measurement tier

| Crate | Tier | Why | MS items N/A |
|---|---|---|---|
| math-graph | T2 | CSR graph storage and reachability; storage math | MS-6 (no service or deployment to attach percentile budgets to), MS-7 (not distributed as a binary), MS-12 (no telemetry or sampling estimators) |

All items not listed N/A apply at the T2 column of the measurement
standard (MS-1 is this declaration; gating where the column marks G,
advisory where it marks A).
