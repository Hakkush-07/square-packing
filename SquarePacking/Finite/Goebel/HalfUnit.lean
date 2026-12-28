module

public import SquarePacking.Finite.Goebel.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite input needed to lower the half-unit cutoff

The rational layouts in verification/external/goebel/half-unit cover the
finite input. The unconditional bound side_half takes over from 10,000.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.HalfUnit

open Real WastedSpace WastedSpace.Staircase WastedSpace.CompressionAngles
open WastedSpace.NonintegerOptima

/-- Each certificate is a smaller grid with an offset and a surplus. -/
def Certificates : Prop :=
  ∀ n : ℕ, 1948 ≤ n → n < 10000 →
    let k := Nat.sqrt n
    n = k ^ 2 ∨ (2 * k + 1) ^ 2 < 4 * n ∨
      ∃ (m e : ℕ) (h θ : ℝ), m ≤ k ∧ n ≤ k ^ 2 + e ∧ 0 ≤ h ∧
        ((k : ℝ) + h - 1 / 2) ^ 2 < n ∧
        Fits {0, θ} (box (m + h) (m + h)) ((m : ℝ) ^ 2 + e)

/-- With the finite layouts, two orientations suffice from 1,948 tiles onward. -/
theorem side_half_from_1948 (checked : Certificates) {n : ℕ} (hn : 1948 ≤ n) :
    side 2 n < √n + 1 / 2 := by
  rcases lt_or_ge n 10000 with small | big
  · let k := Nat.sqrt n
    have sqx : (√(n : ℝ)) ^ 2 = n := sq_sqrt (Nat.cast_nonneg _)
    have xp := sqrt_nonneg (n : ℝ)
    rcases checked n hn small with eq | next | ⟨m, e, h, θ, le, enough, hp, lower, base⟩
    · apply (side_le (grid (by decide : 1 ≤ 2) eq.le)).trans_lt
      have ce : (n : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast eq
      change (k : ℝ) < _
      nlinarith
    · have fit : n ≤ (k + 1) ^ 2 := by simpa [sq, k] using (Nat.lt_succ_sqrt n).le
      have cn : (2 * (k : ℝ) + 1) ^ 2 < 4 * n := by exact_mod_cast next
      apply (side_le (grid (by decide : 1 ≤ 2) fit)).trans_lt
      push_cast
      nlinarith
    · have count : (n : ℝ) ≤ (k : ℝ) ^ 2 + e := by exact_mod_cast enough
      have pack := Composition.extend (by simp : 0 ∈ ({0, θ} : Set ℝ)) le hp base
      apply (fit_side (by positivity) (pack.lower count)).trans_lt
      nlinarith
  · exact side_half big

end SquarePacking.Goebel.HalfUnit
