/-
  Group laws (math-cat `Group` at the Lean tier).

  The classical derivation the law harnesses sample: a left inverse
  plus associativity plus a left identity forces the right inverse and
  the right identity. Pure equational reasoning; core-only.
-/

namespace MathKitProofs.Group

variable {α : Type}

/-- Every inverse is also a right inverse: `a * a⁻¹ = e`, derived
from the left laws alone (the textbook equational chain). -/
theorem right_inv
    (mul : α → α → α) (e : α) (inv : α → α)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (left_id : ∀ a, mul e a = a)
    (left_inv : ∀ a, mul (inv a) a = e)
    (a : α) : mul a (inv a) = e := by
  have h2 : mul (inv (inv a)) (inv a) = e := left_inv (inv a)
  have h3 : mul (inv a) a = e := left_inv a
  have h4 : mul e (inv a) = inv a := left_id (inv a)
  calc mul a (inv a)
      = mul e (mul a (inv a)) := (left_id (mul a (inv a))).symm
    _ = mul (mul (inv (inv a)) (inv a)) (mul a (inv a)) := by rw [h2]
    _ = mul (inv (inv a)) (mul (inv a) (mul a (inv a))) := assoc _ _ _
    _ = mul (inv (inv a)) (mul (mul (inv a) a) (inv a)) := by
          rw [assoc (inv a) a (inv a)]
    _ = mul (inv (inv a)) (mul e (inv a)) := by rw [h3]
    _ = mul (inv (inv a)) (inv a) := by rw [h4]
    _ = e := h2

/-- The unit is a right identity, derived from the left laws. -/
theorem right_id
    (mul : α → α → α) (e : α) (inv : α → α)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (left_id : ∀ a, mul e a = a)
    (left_inv : ∀ a, mul (inv a) a = e)
    (a : α) : mul a e = a := by
  have hri := right_inv mul e inv assoc left_id left_inv a
  calc mul a e
      = mul a (mul (inv a) a) := by rw [left_inv a]
    _ = mul (mul a (inv a)) a := (assoc a (inv a) a).symm
    _ = mul e a := by rw [hri]
    _ = a := left_id a

end MathKitProofs.Group
