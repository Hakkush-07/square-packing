module

public import SquarePacking.Finite.Goebel.Variable
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Waste at a fixed fractional part with two orientations

Target area (k+y-δ)² and use tolerance δ at the smaller fraction y-δ.
This retains the dependence on the distance 1-y to the next integer.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real Filter WastedSpace

theorem fixed_fraction_waste {k : ℕ} {y δ : ℝ} (hd : 0 < δ) (le : δ ≤ y) (hy : y < 1)
    (budget : 27 * (1 - y + δ) ≤ 2 * k * δ ^ 3) :
    orientationWaste 2 (k + y) ≤ (2 * (k + y) - δ) * δ := by
  classical
  have yp := hd.trans_le le
  have tr : 3 / δ * (δ / 3) = 1 := by field_simp
  obtain ⟨_, hi, c, _, _, _, _, _, _, fit⟩ :=
    calibrated_stacks tr (by positivity) (sub_nonneg.mpr le) (by linarith)
  have big : (1 - (y - δ)) * (3 / δ) ^ 3 ≤ 2 * (k : ℝ) := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [budget]
  have pack := fit k (by linarith)
  apply restricted_of_fits (by positivity) {0, arccos c}
  · exact (Finset.card_insert_le ..).trans (by simp)
  simp only [Finset.coe_insert, Finset.coe_singleton]
  apply pack.mono
  · rintro p ⟨a, b, d, e⟩
    exact ⟨a, by linarith, d, by linarith⟩
  exact le_of_eq (by ring)

/-- An eventual upper bound with arbitrarily small slack in the coefficient. -/
theorem fixed_fraction_eventually {y ε : ℝ} (yp : 0 < y) (hy : y < 1) (ep : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, orientationWaste 2 (k + y) ≤
      (3 * (4 * (1 - y)) ^ (1 / 3 : ℝ) + ε) * (k : ℝ) ^ (2 / 3 : ℝ) := by
  let C := 3 * (4 * (1 - y)) ^ (1 / 3 : ℝ)
  let w := C / 2 + ε / 4
  have cp : 0 < C := by unfold C; have := sub_pos.mpr hy; positivity
  have wp : 0 < w := by unfold w; positivity
  have margin : 27 * (1 - y) < 2 * w ^ 3 := by
    have id : ((4 * (1 - y)) ^ (1 / 3 : ℝ)) ^ 3 = 4 * (1 - y) := by
      simpa using rpow_inv_natCast_pow (by linarith : 0 ≤ 4 * (1 - y)) (by decide : (3 : ℕ) ≠ 0)
    have better := pow_lt_pow_left₀ (show C / 2 < w by unfold w; linarith)
      (half_pos cp).le (by decide : (3 : ℕ) ≠ 0)
    unfold C at better
    linarith only [better, id]
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := tendsto_const_nhds.div_atTop (a := w) grow
  filter_upwards [eventually_ge_atTop 1, small.eventually (gt_mem_nhds yp),
    small.eventually (gt_mem_nhds (show 0 < (2 * w ^ 3 - 27 * (1 - y)) / 27 by linarith)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * y * w / ε)] with k hk low mid large
  let t := (k : ℝ) ^ (1 / 3 : ℝ)
  have tp : 0 < t := by unfold t; positivity
  have cube : t ^ 3 = k := by
    simpa [t] using rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) k) (by decide : (3 : ℕ) ≠ 0)
  change w / t < y at low
  change w / t < (2 * w ^ 3 - 27 * (1 - y)) / 27 at mid
  have budget : 27 * (1 - y + w / t) ≤ 2 * k * (w / t) ^ 3 := by
    rw [div_pow, cube, mul_assoc, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    linarith
  apply (fixed_fraction_waste (by positivity) low.le hy budget).trans
  have sq : (k : ℝ) ^ (2 / 3 : ℝ) = t ^ 2 := by
    unfold t
    rw [← rpow_mul_natCast (Nat.cast_nonneg k)]
    norm_num
  rw [sq]
  apply le_of_mul_le_mul_right _ tp
  rw [mul_assoc, div_mul_cancel₀ _ tp.ne', mul_assoc, ← pow_succ, cube]
  change _ ≤ (C + ε) * _
  linarith only [(div_le_iff₀ ep).mp large, mul_pos (div_pos wp tp) wp,
    congrArg (fun x : ℝ => k * x) (show w = C / 2 + ε / 4 from rfl)]

end SquarePacking.Goebel.Bands
