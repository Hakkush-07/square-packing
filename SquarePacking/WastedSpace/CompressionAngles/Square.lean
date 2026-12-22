module

public import SquarePacking.WastedSpace.CompressionAngles.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single square with three simultaneous population estimates -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace Scale

variable (s : Scale)

/-- Place one compressed band alongside the upright core and one above.
The counted subsets are nested because both bands use the same tilts. -/
theorem square {k : ℕ} (lo : 2 * (s.B : ℝ) ≤ k) (cap : (k : ℝ) ≤ s.q ^ 8) :
    ∃ (L : ℝ) (P : ℝ → ℝ), 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - 2 * s.q ^ 13 ≤ ∑ θ ∈ ({0} : Finset ℝ), P θ ∧
      (k : ℝ) ^ 2 - 50 * s.q ^ 9 ≤ ∑ θ ∈ s.two, P θ ∧
      (k : ℝ) ^ 2 - 21000 * s.q ^ 6 ≤ ∑ θ ∈ s.three, P θ ∧
      Supplies s.four (box L L) ((k : ℝ) ^ 2 - 17000 * s.q ^ 3) P := by
  have q := s.qp
  let m := k - s.B
  let L := (m : ℝ) + s.h
  have kb : s.B ≤ k := (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) s.B])
  have km : (m : ℝ) = (k : ℝ) - s.B := Nat.cast_sub kb
  have mb : s.B ≤ m := (Nat.cast_le (α := ℝ)).mp (by linarith)
  have le : (m : ℝ) ≤ s.q ^ 8 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans cap
  have eq : L = (k : ℝ) - (s.B - s.h) := by unfold L; linarith
  have lt : L < (k : ℝ) := by linarith [s.hi]
  obtain ⟨a, an, a₂, a₃, pa⟩ := s.band (ℓ := m) mb le (by simp) (by simp)
  obtain ⟨b, bn, b₂, b₃, pb⟩ := s.band (ℓ := L) kb cap (by linarith)
    (by rw [eq, sub_sub_cancel]; exact s.loss)
  have core := (Fits.grid (A := {0}) (by simp) m m).single
    (show (0 : ℝ) ∈ (s.four : Set ℝ) by simp [four])
  have whole := Frame.assemble_square core (show L = m + s.h from rfl) s.hp pa pb
  have side : (k : ℝ) ^ 2 - L ^ 2 ≤ 8 * s.q ^ 3 := by
    have cap' : (k : ℝ) ≤ s.B * s.q ^ 3 := by rw [s.power]; linarith
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right s.loss (by positivity : 0 ≤ s.q ^ 3),
      mul_le_mul_of_nonneg_right cap' (sub_nonneg.mpr s.hi.le), sq_nonneg (s.B - s.h)]
  have bal : m * (m : ℝ) + m * s.h + L * s.h = L ^ 2 := by unfold L; ring
  refine ⟨L, atAngle 0 (m * (m : ℝ)) + a + b, add_nonneg (by positivity) s.hp, lt,
    ?_, ?_, ?_, whole.lower ?_ le_rfl⟩
  · have core_size : (k : ℝ) ^ 2 - 2 * s.q ^ 13 ≤ m * (m : ℝ) := by
      rw [km, s.power]
      linarith only [mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ s.q ^ 5),
        show 0 ≤ s.q ^ 10 by positivity]
    simp only [Pi.add_apply, Finset.sum_add_distrib,
      mass (show (0 : ℝ) ∈ ({0} : Finset ℝ) by simp), Finset.sum_singleton]
    linarith only [core_size, show 0 ≤ a 0 from an 0, show 0 ≤ b 0 from bn 0]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, mass (show (0 : ℝ) ∈ s.two by simp [two])]
    linarith only [bal, side, a₂, b₂, pow_le_pow_right₀ q (show 3 ≤ 9 by decide),
      show 0 ≤ s.q ^ 3 by positivity]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, mass (show (0 : ℝ) ∈ s.three by simp [three])]
    linarith only [bal, side, a₃, b₃, pow_le_pow_right₀ q (show 3 ≤ 6 by decide),
      show 0 ≤ s.q ^ 3 by positivity]
  · linarith only [bal, side, show 0 ≤ s.q ^ 3 by positivity]

end Scale

end SquarePacking.WastedSpace.CompressionAngles
