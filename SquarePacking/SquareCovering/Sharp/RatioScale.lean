module

public import SquarePacking.SquareCovering.Profile.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Identifying the column scales directly from the covering profile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

/-- For gap Δ > 0, write e = x⁻²⁴ and d = e². -/
def inverseScale (L : ℝ) := (L / (⌈L⌉₊ - L)) ^ (1 / 120 : ℝ)

theorem ratio_scale {L : ℝ} (hl : 1 ≤ L) (far : 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ)) :
    let x := inverseScale L
    0 < x ∧ L ≤ x ^ 120 ∧ profile L = (⌈L⌉₊ - L) * x ^ 72 ∧
      L = profile L * x ^ 48 ∧ x ^ 36 ≤ profile L ∧ profile L ≤ x ^ 72 := by
  intro x
  let Δ := (⌈L⌉₊ : ℝ) - L
  have pl := zero_lt_one.trans_le hl
  have lo : L ^ (-(3 / 7) : ℝ) ≤ Δ := by
    rw [Real.rpow_neg pl.le, ← one_div]
    exact (div_le_iff₀ (by positivity)).mpr far
  have pd := (Real.rpow_pos_of_pos pl _).trans_le lo
  have hd : Δ ≤ 1 := by unfold Δ; linarith only [Nat.ceil_lt_add_one pl.le]
  have px : 0 < x := Real.rpow_pos_of_pos (div_pos pl pd) _
  have eq : L = Δ * x ^ 120 := by
    change L = Δ * ((L / Δ) ^ (1 / 120 : ℝ)) ^ 120
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ L / Δ)]
    norm_num
    field_simp
  have prof : profile L = Δ * x ^ 72 := by
    rw [profile, Profile.last hl lo]
    apply le_antisymm
    · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
      rw [Profile.outer_pow pl.le pd.le, eq]
      exact le_of_eq (by ring)
    · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
      rw [Profile.outer_pow pl.le pd.le, eq]
      exact le_of_eq (by ring)
  have big : 1 ≤ Δ * x ^ 36 := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [one_pow]
    apply (one_le_pow₀ far (n := 7)).trans_eq
    change (Δ * L ^ (3 / 7 : ℝ)) ^ 7 = _
    rw [mul_pow, ← Real.rpow_mul_natCast pl.le]
    norm_num
    rw [eq]
    ring
  refine ⟨px, eq.trans_le (mul_le_of_le_one_left (by positivity) hd), prof, ?_, ?_, ?_⟩
  · rw [prof, eq]; ring
  · rw [prof]
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ x ^ 36) big).trans_eq (by ring)
  · rw [prof]; exact mul_le_of_le_one_left (by positivity) hd

end SquarePacking.SquareCovering.Sharp
