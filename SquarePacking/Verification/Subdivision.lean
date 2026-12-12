module

public import Mathlib.Data.Nat.Basic

/-! # Checking binary subdivisions encoded in preorder

A character either identifies a terminal test or tells us how to split a box.
The depth limit bounds recursion. Returning the unused suffix lets the right
child start exactly where the left child finished.
-/

@[expose] public section
namespace SquarePacking.Verification

structure Subdivision (Box : Type) where
  lower : Box → Char → Box
  upper : Box → Char → Box
  leaf : Char → Bool
  accepts : Box → Char → Bool

namespace Subdivision
variable {Box : Type} (test : Subdivision Box)

def replay : ℕ → Box → List Char → Option (List Char)
  | _, _, [] => none
  | 0, q, i :: rest => if test.leaf i && test.accepts q i then some rest else none
  | n + 1, q, i :: rest =>
    if test.leaf i then
      if test.accepts q i then some rest else none
    else do
      let r ← replay n (test.lower q i) rest
      replay n (test.upper q i) r

/-- A successful traversal proves any property established on accepted leaves
and inherited from the two children of a split. -/
theorem sound {P : Box → Prop}
    (accept : ∀ q i, test.accepts q i = true → P q)
    (join : ∀ q i, P (test.lower q i) → P (test.upper q i) → P q)
    {n : ℕ} {q : Box} {input rest : List Char}
    (h : test.replay n q input = some rest) : P q := by
  induction n generalizing input rest q with
  | zero =>
    cases input with
    | nil => simp [replay] at h
    | cons i tail =>
      simp only [replay] at h
      split at h
      · exact accept q i (Bool.and_eq_true_iff.mp (by assumption :
          test.leaf i && test.accepts q i)).2
      · cases h
  | succ n ih =>
    cases input with
    | nil => simp [replay] at h
    | cons i tail =>
      simp only [replay] at h
      split at h
      · split at h
        · exact accept q i (by assumption)
        · cases h
      · cases e : test.replay n (test.lower q i) tail with
        | none => simp [e] at h
        | some r =>
          have hr : test.replay n (test.upper q i) r = some rest := by simpa [e] using h
          exact join q i (ih e) (ih hr)

end Subdivision
end SquarePacking.Verification
