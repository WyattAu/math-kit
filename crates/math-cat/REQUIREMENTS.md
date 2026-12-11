# REQUIREMENTS.md — math-cat

Proof tiers for the law-checked category theory and algebra crate.
Claims live at named tiers (ADR-0026); this file lists the evidence
per tier (A3 acceptance).

## Property tier (property tests, `laws` feature + `tests/`)

The abstract trait laws are the API: `laws::semigroup` / `monoid` /
`group` / `category` run over each instance's sample domain in
`tests/instances.rs` (256 cases per law). An instance whose harness
is not called does not exist under ADR-0026.

## Model-checking tier (kani, `src/verify.rs`)

**Tier note:** the abstract trait laws — arbitrary instances over
arbitrary sample domains — remain claims of the property-test tier
and the Lean tier (math-kit-proofs v0.1.0, in the repo's `proofs/`
package). Kani cannot check laws over arbitrary instances (an
instance is a trait impl, not data), so the model-checking tier
covers the CONCRETE side: bounded instances mirroring the registered
test-instance shapes (wrapping arithmetic, `max`), a concrete small
morphism type (wrapping affine maps), and the sealed `Injective`
combinators — each checked EXHAUSTIVELY over symbolic domains,
which sampling cannot reach. Verified with cargo-kani 0.67.0,
Lean-free, on 2026-12-03; rerun via `cargo kani` from the crate
directory.

| ID | Property | Harness | Result |
|---|---|---|---|
| P1 | Semigroup associativity exact on the full `i64` domain (wrapping addition; `max`) — the two registered instance shapes | `wrapping_add_semigroup_associativity_is_exact`, `max_semigroup_associativity_is_exact` | VERIFIED (full `i64` domain) |
| P2 | Group laws of the wrapping instance: identity left/right, inverse left/right, exact modulo 2⁶⁴ | `wrapping_group_identity_and_inverse_hold` | VERIFIED (full `i64` domain) |
| P3 | Category laws on a concrete small morphism type (wrapping affine maps): composition ≡ pointwise application, identity left/right, associativity | `affine_composition_agrees_with_pointwise_application`, `affine_identity_acts_left_and_right`, `affine_composition_is_associative` | VERIFIED (full `i8` domain; \|mul\| ≤ 3 — see bounds) |
| P4 | `Injective` witness totality: sealed combinators total and exact on symbolic input, `pair_inj` recovers the input exactly, equal images imply equal inputs, depth lineage exact | `injective_witnesses_are_total_and_exact` | VERIFIED (1052 checks, full `i64` domain) |

7 harnesses, 0 failures. Bounds: affine morphisms are `i8`
(width-independent laws; a 64-bit multiplier stalls bounded model
checking — the SAT encoding of multiplier equivalence is
exponential in width). Symbolic multipliers are further bounded to
\|mul\| ≤ 3 in the associativity/agreement harnesses for the same
reason; addends stay full-domain. `assert_eq!` (kani's Format
machinery) also stalled the affine harnesses; plain `assert!` is
used there. Adder/comparator-only properties (P1, P2) run on the
full `i64` domain.

## Lean tier

Claimed in `proofs/` (math-kit-proofs v0.1.0): the abstract laws —
semigroup associativity, monoid/group identity and inverse, category
identity and associativity, reachability algebra. The kani tier
above adds exhaustive concrete-domain coverage; the two tiers are
complementary, not redundant.

## Measurement tier

| Crate | Tier | Why | MS items N/A |
|---|---|---|---|
| math-cat | T2 | Category and algebra laws; correctness contract, no runtime service | MS-6 (no service or deployment to attach percentile budgets to), MS-7 (not distributed as a binary), MS-12 (no telemetry or sampling estimators) |

All items not listed N/A apply at the T2 column of the measurement
standard (MS-1 is this declaration; gating where the column marks G,
advisory where it marks A).
