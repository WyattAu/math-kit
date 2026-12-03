# math-kit-proofs

Formal proofs for the math-kit algebra. Lean 4, core-only (no
mathlib), zero-sorry. Package standard: `engineering-standards/docs/lean-pkg.md`
(LP-1..LP-8); toolchain pinned at the fleet baseline `v4.35.0` (LP-2).

## What is proven

| Module | Theorems | Mirrors |
|---|---|---|
| `semigroup` | `foldl_seed_assoc`, `total_fold_agrees` | math-cat `Semigroup.associative` — the grouping-independence property the `laws` harness property-tests |
| `monoid` | `foldl_seed_leftid`, `foldl_eq_foldr` | math-cat `Monoid` — unit-seeded folds agree left/right |
| `group` | `right_inv`, `right_id` | math-cat `Group` — left laws force the right laws (textbook derivation) |
| `category` | `comp_assoc`, `id_comp_left`, `id_comp_right` | math-cat `Category` — concrete category of binary relations |
| `reachability` | `reflexive`, `transitive`, `mono`, `least_fixpoint` | math-graph X-3 — `Reach` as reflexive-transitive closure; `least_fixpoint` is why the Warshall oracle is exact |

The `laws` feature in the Rust crates stays the fast feedback tier
(property tests); this package is the proof tier for the same laws.
Modules are import-free (LP-5): shared reasoning is restated and tied
by construction, not merged.

## Build

```sh
~/.elan/bin/lake build   # or any lake resolving leanprover/lean4:v4.35.0
```

## Zero-sorry gate (LP-3)

CI fails on any `declaration uses 'sorry'` warning:

```sh
lake build 2>&1 | tee build.log && ! grep -q "declaration uses" build.log
```

## Axiom inventory (LP-4)

No `axiom` declarations in this package. No `native_decide` uses.
Verified at v4.35.0 (`#print axioms` on every public theorem): ten of
thirteen theorems depend on **no axioms at all**; the three
`category` theorems depend only on Lean's kernel-builtin
`[propext, Quot.sound]` (via `funext`). No `Classical.choice` — every
proof is constructive. The CI sorry-gate greps the build log; the
`#print axioms` sweep runs locally per release (scriptable via
`lake env lean` with the module imports).

## Claims discipline

Proof tier: **lean** (this package). The Rust crates claim
construction and property-test tiers; nothing in their docs claims a
lean tier until a theorem here pins it.
