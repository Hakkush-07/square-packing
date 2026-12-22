module

public import SquarePacking.WastedSpace.CompressionAngles.Ends
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single tilt for the four staircase ends -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- When B = q³ and W = 4q², the cost per end is at most 32q². The
angle is independent of the lift w and hence of the choice of band. -/
theorem uniform_ends (f : Frame) {q h : ℝ} {W : ℕ} (hq : 100 ≤ q)
    (width : (W : ℝ) = 4 * q ^ 2) (lo : q ^ 3 - 1 ≤ h) (hi : h ≤ q ^ 3)
    (rise : f.t * h ≤ 5) :
    ∃ α : ℝ, ∀ w ∈ Icc ((W : ℝ) + 1) (W + 1 + 1),
      Fits {0, f.β, α} (f.trapezoid w h) (f.area w h - 32 * q ^ 2) := by
  let z := (1 + 1 / q) / q
  let c := (1 - z ^ 2) / (1 + z ^ 2)
  let s := 2 * z / (1 + z ^ 2)
  have qp : 0 < q := by linarith
  have zp : 0 < z := by unfold z; positivity
  have unit : c ^ 2 + s ^ 2 = 1 := by unfold c s; field_simp; ring
  have cu : c < 1 := by
    unfold c
    rw [div_lt_iff₀ (by positivity)]
    linarith [pow_pos zp 2]
  obtain ⟨-, fit, cl, sp⟩ := column_height (show 64 ≤ q by linarith) le_rfl
  change 8 / 9 < c at cl
  change 0 < s at sp
  have cp : 0 < c := by linarith
  have su : s * q ≤ 4 := by
    have zq : z * q ≤ 2 := by
      unfold z
      rw [div_mul_cancel₀ _ qp.ne']
      linarith [(div_le_iff₀ qp).mpr (by linarith : (1 : ℝ) ≤ 1 * q)]
    unfold s
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have ds : 1 - c ≤ s := by nlinarith [mul_pos cp (sub_pos.mpr cu)]
  have pu : s / c * q ≤ 5 := by rw [div_mul_eq_mul_div, div_le_iff₀ cp]; linarith
  have pp : 0 < s / c := by positivity
  have pl : s / c ≤ 1 := by nlinarith
  have sq : 100 * q ≤ q ^ 2 := by nlinarith
  have cube : 100 * q ^ 2 ≤ q ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg q)]
  have hp : 0 ≤ h := by linarith
  have space : (W + 9 : ℝ) * (s / c) ≤ 25 * q := by
    rw [width]
    linarith only [mul_le_mul_of_nonneg_right pu qp.le, pl, hq]
  have tilt : h * (s + (1 - c)) ≤ 8 * q ^ 2 := by
    have t := mul_le_mul hi (show s + (1 - c) ≤ 2 * s by linarith)
      (by linarith : 0 ≤ s + (1 - c)) (by positivity)
    linarith only [t, mul_le_mul_of_nonneg_right su (sq_nonneg q)]
  have narrow : (W + 9 : ℝ) * c + s ≤ W + 1 := by
    rw [width]
    change (4 * q ^ 2 + 9) * c + s ≤ 4 * q ^ 2 + 1 - 13 / q at fit
    exact fit.trans (sub_le_self _ (by positivity))
  refine ⟨-Real.arccos c, fun w hw => ?_⟩
  apply (staircase_end f W unit cl cu sp narrow hw rise
    (space.trans (by linarith)) (A := {0, f.β, -Real.arccos c}) (by simp) (by simp)).lower
  linarith only [space, tilt, mul_le_mul_of_nonneg_left pl (Nat.cast_nonneg (α := ℝ) W),
    width, sq, hq]

end SquarePacking.WastedSpace.CompressionAngles
