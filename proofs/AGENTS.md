# AGENTS.md — math-kit-proofs (Lean package)

The A3 proof tier for math-kit: math-cat laws and math-graph
reachability algebra as machine-checked theorems.

## Rules

- **Toolchain is pinned** at `leanprover/lean4:v4.35.0` (LP-2, the
  fleet baseline). Bumps are PRs with a full green build.
- **Zero sorry** (LP-3): CI greps the build log for
  `declaration uses`; any hit fails the job.
- **Import-free modules** (LP-5): modules never import each other; no
  umbrella file. Shared reasoning is restated locally (see the seed
  lemmas in `monoid.lean` vs `semigroup.lean`).
- **Every file reachable from a root** (LP-6): add new modules to the
  `roots` list in `lakefile.toml` in the same commit.
- **No mathlib**: core-only (Init/Std). If a proof seems to need
  mathlib, restate the statement to linear/structural reasoning or
  split it — the algebra here is intentionally elementary.
- **Axiom inventory** (LP-4): any `axiom` or `native_decide` must be
  listed in README.md with justification, in the same commit.
- Claims in Rust-crate docs may cite this package only at a pinned
  version tag (LP-7).
