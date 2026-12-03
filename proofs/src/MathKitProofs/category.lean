/-
  Category laws for the composition of binary relations
  (math-cat `Category` at the Lean tier, over the concrete category
  every graph algorithm lives in: relations and their composition).

  Composition associativity and the two identity laws — the laws the
  `laws` harness property-tests over random relation tables. The
  reachability algebra (see `MathKitProofs.reachability`) builds
  directly on this structure. Core-only; no mathlib.
-/

namespace MathKitProofs.Category

/-- A binary relation on `α`. -/
def Rel (α : Type) := α → α → Prop

/-- The identity morphism of the relation category. -/
def Id (α : Type) : Rel α := fun a b => a = b

/-- Composition: `a (R ; S) c` iff some `b` carries `a` to `b` and
`b` to `c`. -/
def Comp {α : Type} (R S : Rel α) : Rel α :=
  fun a c => ∃ b, R a b ∧ S b c

/-- Composition is associative (pointwise Iff form, then funext +
propext). -/
theorem comp_assoc_pointwise {α : Type} (R S T : α → α → Prop) (a c : α) :
    ((∃ b, (∃ y, R a y ∧ S y b) ∧ T b c) ↔ (∃ y, R a y ∧ (∃ b, S y b ∧ T b c))) := by
  constructor
  · rintro ⟨b, ⟨y, hxy, hby⟩, hbt⟩
    exact ⟨y, hxy, b, hby, hbt⟩
  · rintro ⟨y, hxy, b, hby, hbt⟩
    exact ⟨b, ⟨y, hxy, hby⟩, hbt⟩

/-- Composition is associative. -/
theorem comp_assoc {α : Type} (R S T : Rel α) :
    Comp (Comp R S) T = Comp R (Comp S T) := by
  apply funext; intro a
  apply funext; intro c
  apply propext
  exact comp_assoc_pointwise R S T a c

/-- The identity composes on the left as the identity. -/
theorem id_comp_left {α : Type} (R : Rel α) : Comp (Id α) R = R := by
  apply funext; intro a
  apply funext; intro c
  apply propext
  constructor
  · rintro ⟨b, hab, hbc⟩
    -- hab : a = b, so R a c follows from R b c
    subst hab
    exact hbc
  · intro hrc
    exact ⟨a, rfl, hrc⟩

/-- The identity composes on the right as the identity. -/
theorem id_comp_right {α : Type} (R : Rel α) : Comp R (Id α) = R := by
  apply funext; intro a
  apply funext; intro c
  apply propext
  constructor
  · rintro ⟨b, hab, hbc⟩
    -- hbc : b = c, so R a c follows from R a b
    subst hbc
    exact hab
  · intro hrc
    exact ⟨c, hrc, rfl⟩

end MathKitProofs.Category
