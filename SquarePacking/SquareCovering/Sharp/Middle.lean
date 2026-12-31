module

public import SquarePacking.SquareCovering.Sharp.ColumnScale
public import SquarePacking.SquareCovering.Sharp.CleanColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform vertical flatness on the middle scale without a logarithmic cutoff -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L x W A α : ℝ}

/-- Write d = x⁻⁴⁸. For W comparable with Ld the exceptional fraction is O(1/x).
The excess may be strictly smaller than W. -/
theorem middle_flat (pa : 0 < A) (ha : 0 < α) :
    ∃ C > (0 : ℝ), ∃ X ≥ (2 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x W : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → X ≤ x →
      (n - L ^ 2 : ℝ) ≤ W → x ^ 36 ≤ W → W ≤ A * x ^ 72 → L ≤ W * x ^ 48 →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * W * x ^ 47) ∧
        ∀ a ∈ Icc 0 L, a ∉ U → ∀ y ∈ Icc 0 L,
          verticalFlat (complete t L) (1 / x ^ 48) α (a, y) := by
  obtain ⟨K, pk, control⟩ := mass_control
  obtain ⟨C, pc, speed⟩ := speed_cost
  have pt := transportFactor_pos
  refine ⟨columnFactor C A, by unfold columnFactor; positivity,
    max 2 (flatFactor (sourceFactor K) A / α), le_max_left .., ?_⟩
  intro n t L x W c hl opt big ew lb up size
  obtain ⟨x2, cost⟩ := max_le_iff.mp big
  have hx : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have large : 1 ≤ W * (1 / x ^ 32) := by
    rw [← mul_div_assoc, mul_one]
    exact (one_le_div (by positivity)).mpr ((power_mono hx (by decide)).trans lb)
  obtain ⟨iw, bound⟩ := speed c hl opt ew (by positivity : 0 < 1 / x ^ 32) large
  have m := (column_flat_cost hx pa (sourceFactor_nonneg pk.le) (ew.trans up)).trans
    (show flatFactor (sourceFactor K) A / x ≤ α * 10 ^ 2 by
      have h := (div_le_iff₀ ha).mp cost
      rw [div_le_iff₀ px]
      linarith [mul_pos ha px])
  obtain ⟨hh, room⟩ := column_room x2
  obtain ⟨U, mu, su, good⟩ := straight_flat c hl opt pk.le (control hl c)
    (by positivity) (by positivity) hh (by positivity) (by positivity) room iw
    (bound.trans (column_speed_cost hx pc hl lb size)) m
  exact ⟨U, mu, su.trans (ENNReal.ofReal_le_ofReal (column_width hx pa pc ew lb up)), good⟩

theorem ratio_width {C E : ℝ} {U : Set ℝ} (pc : 0 < C) (hx : 1 ≤ x)
    (ew : E ≤ W) (lb : x ^ 36 ≤ W)
    (cost : volume U * ENNReal.ofReal (W * x ^ 23) ≤
      ENNReal.ofReal (C * E / (1 / x * (1 / x ^ 48) ^ 2))) :
    volume U ≤ ENNReal.ofReal (C * W * x ^ 47) := by
  have px : 0 < x := by linarith
  have pw := lt_of_lt_of_le (show 0 < x ^ 36 by positivity) lb
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    (show 0 < W * x ^ 23 by positivity)).ne' ENNReal.ofReal_ne_top).mp
  apply cost.trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have le := (power_mono hx (by decide : 27 ≤ 36)).trans lb
  calc
    _ = C * E * x ^ 97 := by field_simp
    _ ≤ C * W * x ^ 97 := by gcongr
    _ = C * W * x ^ 70 * x ^ 27 := by ring
    _ ≤ C * W * x ^ 70 * W := mul_le_mul_of_nonneg_left le (by positivity)
    _ = _ := by ring

end SquarePacking.SquareCovering.Sharp
