/-
  Monoid fold laws (math-cat `Monoid` at the Lean tier).

  With an identity element, the seed becomes irrelevant: folding over
  a list left-associated with the unit equals folding right-associated
  with the unit. Core-only; no mathlib.
-/

namespace MathKitProofs.Monoid

variable {α : Type}

/-- Nonempty lists (restated locally; see
`MathKitProofs.Semigroup.NEList` — modules are import-free per LP-5). -/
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

/-- Total-fold grouping independence over nonempty lists (restated
locally; the module set is import-free per LP-5, so the semigroup
theorem cannot be referenced here). -/
private theorem totalAgrees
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

/-- Seed regrouping (restated locally; LP-5 import-free modules). -/
private theorem seedAssoc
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

/-- A unit seed is invisible to a left-fold (the left identity law). -/
theorem foldl_seed_leftid
    (mul : α → α → α) (e : α)
    (left_id : ∀ a, mul e a = a)
    : ∀ (l : List α) (b : α),
      List.foldl mul (mul e b) l = List.foldl mul b l := by
  intro l
  induction l with
  | nil =>
    intro b
    calc List.foldl mul (mul e b) [] = mul e b := rfl
      _ = b := left_id b
      _ = List.foldl mul b [] := rfl
  | cons x xs _ =>
    intro b
    calc List.foldl mul (mul e b) (x :: xs)
        = List.foldl mul (mul (mul e b) x) xs := rfl
      _ = List.foldl mul (mul b x) xs := by rw [left_id b]
      _ = List.foldl mul b (x :: xs) := rfl

/-- The monoid fold-agreement theorem: left- and right-associated
folds seeded with the unit agree on every nonempty list — the
identity removes the head/last asymmetry the semigroup version
needs. -/
theorem foldl_eq_foldr
    (mul : α → α → α) (e : α)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (left_id : ∀ a, mul e a = a)
    (right_id : ∀ a, mul a e = a)
    : ∀ (l : NEList α), foldlNE mul e l = foldrNE mul l := by
  intro l
  induction l with
  | single b =>
    calc foldlNE mul e (.single b) = mul e b := rfl
      _ = b := left_id b
      _ = foldrNE mul (.single b) := rfl
  | cons b rest _ =>
    calc foldlNE mul e (.cons b rest)
        = foldlNE mul (mul e b) rest := rfl
      _ = mul (mul e b) (foldrNE mul rest) := totalAgrees mul assoc rest (mul e b)
      _ = mul b (foldrNE mul rest) := by rw [left_id]
      _ = foldrNE mul (.cons b rest) := rfl

end MathKitProofs.Monoid
