/-
  Semigroup fold laws (math-cat `Semigroup.associative` at the Lean tier).

  The property the `laws` feature property-tests — any grouping of a
  total fold yields the same result — as a theorem: the left-associated
  total fold over a nonempty list equals the right-associated total
  fold. Core-only; no mathlib.
-/

namespace MathKitProofs.Semigroup

variable {α : Type}

/-- Nonempty lists: the shape every total fold actually runs over.
Avoids `List.head`/`getLast` proof plumbing — endpoints are structural. -/
inductive NEList (α : Type) where
  | single (a : α) : NEList α
  | cons (a : α) (rest : NEList α) : NEList α

/-- Left-associated total fold with an explicit seed. -/
def foldlNE (mul : α → α → α) : α → NEList α → α
  | a, .single b => mul a b
  | a, .cons b rest => foldlNE mul (mul a b) rest

/-- Right-associated total fold. -/
def foldrNE (mul : α → α → α) : NEList α → α
  | .single b => b
  | .cons b rest => mul b (foldrNE mul rest)

/-- Seed regrouping over ordinary lists: associativity lets the seed
slide across a left-fold. The induction workhorse, and the exact
statement the `laws` harness fuzzes over random seeds and slices. -/
theorem foldl_seed_assoc
    (mul : α → α → α)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    : ∀ (l : List α) (a b : α),
      List.foldl mul (mul a b) l = mul a (List.foldl mul b l) := by
  intro l
  induction l with
  | nil =>
    intro a b
    calc List.foldl mul (mul a b) [] = mul a b := rfl
      _ = mul a (List.foldl mul b []) := rfl
  | cons x xs ih =>
    intro a b
    calc List.foldl mul (mul a b) (x :: xs)
        = List.foldl mul (mul (mul a b) x) xs := rfl
      _ = mul (mul a b) (List.foldl mul x xs) := ih (mul a b) x
      _ = mul a (mul b (List.foldl mul x xs)) := assoc a b (List.foldl mul x xs)
      _ = mul a (List.foldl mul (mul b x) xs) := by rw [ih b x]
      _ = mul a (List.foldl mul b (x :: xs)) := rfl

/-- The law-harness property at the Lean tier: for every nonempty
list, the left-associated total fold (any seed) equals the seed
composed with the right-associated total fold. Every parenthesization
of `mul` over the list agrees with both. -/
theorem total_fold_agrees
    (mul : α → α → α)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    : ∀ (l : NEList α) (a : α),
      foldlNE mul a l = mul a (foldrNE mul l) := by
  intro l
  induction l with
  | single b =>
    intro a
    calc foldlNE mul a (.single b) = mul a b := rfl
      _ = mul a (foldrNE mul (.single b)) := rfl
  | cons b rest ih =>
    intro a
    calc foldlNE mul a (.cons b rest)
        = foldlNE mul (mul a b) rest := rfl
      _ = mul (mul a b) (foldrNE mul rest) := ih (mul a b)
      _ = mul a (mul b (foldrNE mul rest)) := assoc a b (foldrNE mul rest)
      _ = mul a (foldrNE mul (.cons b rest)) := rfl

end MathKitProofs.Semigroup
