/-
  Reachability algebra (math-graph X-3 at the Lean tier).

  `Reach` is the reflexive-transitive closure of an edge relation —
  the specification math-graph's BFS/Warshall algorithms implement.
  Proven here: reflexivity, transitivity, step-monotonicity (the
  differential-oracle property), and least-fixpoint minimality (the
  property that makes the Warshall oracle exact: any reflexive
  transitive relation containing the edges already contains Reach).

  Core-only; no mathlib.
-/

namespace MathKitProofs.Reachability

/-- Reachability: the least reflexive-transitive relation containing
`step`. The `refl` constructor is the zero-length path; `tail`
extends by one edge. -/
inductive Reach {α : Type} (step : α → α → Prop) : α → α → Prop
  | refl (a : α) : Reach step a a
  | tail {a b c : α} : Reach step a b → step b c → Reach step a c

/-- Reachability is reflexive. -/
theorem reflexive {α : Type} (step : α → α → Prop) (a : α) :
    Reach step a a := .refl a

/-- Reachability is transitive: the load-bearing graph-algebra law. -/
theorem transitive {α : Type} (step : α → α → Prop) {a b c : α}
    (hab : Reach step a b) (hbc : Reach step b c) : Reach step a c := by
  induction hbc with
  | refl => exact hab
  | tail h1 h2 ih => exact .tail ih h2

/-- Step-monotonicity: if every edge of `step1` is an edge of `step2`,
then everything reachable under `step1` is reachable under `step2`.
This is the differential property between an algorithm's worklist and
its specification. -/
theorem mono {α : Type} (step1 step2 : α → α → Prop)
    (h : ∀ x y, step1 x y → step2 x y) {a b : α}
    (hab : Reach step1 a b) : Reach step2 a b := by
  induction hab with
  | refl => exact .refl a
  | tail h1 h2 ih => exact .tail ih (h _ _ h2)

/-- Least-fixpoint minimality: any relation that contains the edges
and is reflexive and transitive already contains Reach. This is what
makes the Warshall oracle exact rather than merely over-approximate:
the closure is the SMALLEST such relation. -/
theorem least_fixpoint {α : Type} (step : α → α → Prop) (R : α → α → Prop)
    (hstep : ∀ x y, step x y → R x y)
    (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    {a b : α} (hab : Reach step a b) : R a b := by
  induction hab with
  | refl => exact hrefl a
  | tail h1 h2 ih => exact htrans _ _ _ ih (hstep _ _ h2)

end MathKitProofs.Reachability
