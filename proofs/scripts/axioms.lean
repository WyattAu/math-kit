/-- Axiom inventory sweep (LP-4): `#print axioms` on every public
theorem. The CI gate fails this file's output on `sorryAx` or
`Classical.choice`; the only acceptable dependencies are none (most
theorems) or Lean's kernel-builtin `[propext, Quot.sound]` (the
`category` module's `funext` uses). Verified at v4.35.0 2026-12-03. -/
import MathKitProofs.semigroup
import MathKitProofs.monoid
import MathKitProofs.group
import MathKitProofs.category
import MathKitProofs.reachability

#print axioms MathKitProofs.Semigroup.foldl_seed_assoc
#print axioms MathKitProofs.Semigroup.total_fold_agrees
#print axioms MathKitProofs.Monoid.foldl_seed_leftid
#print axioms MathKitProofs.Monoid.foldl_eq_foldr
#print axioms MathKitProofs.Group.right_inv
#print axioms MathKitProofs.Group.right_id
#print axioms MathKitProofs.Category.comp_assoc
#print axioms MathKitProofs.Category.id_comp_left
#print axioms MathKitProofs.Category.id_comp_right
#print axioms MathKitProofs.Reachability.reflexive
#print axioms MathKitProofs.Reachability.transitive
#print axioms MathKitProofs.Reachability.mono
#print axioms MathKitProofs.Reachability.least_fixpoint
