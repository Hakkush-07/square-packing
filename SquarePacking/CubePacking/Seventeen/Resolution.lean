module

public import Mathlib.Data.Nat.Bitwise

/-! # A kernel-checked resolution proof for the cube graph

A clause is a natural number with bits 2i and 2i+1 for the positive and negative
literals of variable i. The certificate supplies only references and pivots.
Every step recomputes its conclusion. The final clause must be empty.
-/

@[expose] public section

namespace SquarePacking.CubePacking.Seventeen.Resolution

def literal (w : ℕ → Prop) (i : ℕ) : Prop :=
  if i % 2 = 0 then w (i / 2) else ¬ w (i / 2)

def Holds (w : ℕ → Prop) (c : ℕ) : Prop :=
  ∃ i, c.testBit i = true ∧ literal w i

/-- Toggling a missing pivot merely weakens the resolvent. -/
def resolve (p x y : ℕ) : ℕ :=
  (x ^^^ 2 ^ (2 * p)) ||| (y ^^^ 2 ^ (2 * p + 1))

variable {w : ℕ → Prop}

theorem resolve_sound {x y : ℕ} (p : ℕ) (hx : Holds w x) (hy : Holds w y) :
    Holds w (resolve p x y) := by
  obtain ⟨i, hi, hi'⟩ := hx
  obtain ⟨j, hj, hj'⟩ := hy
  by_cases h : 2 * p = i
  · subst i
    have h' : 2 * p + 1 ≠ j := by
      intro e
      subst j
      have hp : (2 * p + 1) / 2 = p := by omega
      have hw : w p := by simpa [literal] using hi'
      have hn : ¬w p := by simpa [literal, hp] using hj'
      exact hn hw
    exact ⟨j, by simp [resolve, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hj, h'], hj'⟩
  · exact ⟨i, by simp [resolve, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hi, h], hi'⟩

def Models (w : ℕ → Prop) (l : List ℕ) := ∀ c ∈ l, Holds w c

theorem head {c : ℕ} {l : List ℕ} (h : Models w (c::l)) :
    Holds w c := h _ (by simp)

theorem tail {c : ℕ} {l : List ℕ} (h : Models w (c::l)) :
    Models w l := fun _ hm => h _ (List.mem_cons_of_mem _ hm)

theorem absurdEmpty (h : Holds w 0) : False := by
  obtain ⟨i, hi, _⟩ := h
  simp at hi

end SquarePacking.CubePacking.Seventeen.Resolution
