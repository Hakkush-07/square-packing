module

public import SquarePacking.SquareCovering.Inverse.Relative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverting the covering law uniformly over all tile counts -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Inverse

variable {l : Filter ℕ}

/-- Near the upper grid, any fixed positive multiple of the unit
scale saves enough area. No relative estimate is needed here. -/
theorem near_upper (sub : l ≤ atTop) (near : Tendsto gap l (𝓝 0)) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ n in l, q n - side ⊤ n ≤ ε * unitScale n := by
  let L (n : ℕ) := q n - ε * unitScale n
  apply by_restriction
  intro f le bad
  have grow := q_grows.mono_left (le.trans sub)
  have pos := (grow.eventually (eventually_gt_atTop 0)).mono fun _ h => unit_pos h
  have row : ∀ᶠ n in f, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n := by
    filter_upwards [bad, pos] with n h p
    exact ⟨(grid n).trans_lt (not_le.mp (mt sub_le_comm.mpr h)),
      sub_le_self _ (mul_pos pe p).le⟩
  have move (n : ℕ) : q n - L n = ε * unitScale n := sub_sub_cancel ..
  have dist : Tendsto (fun n => (⌈L n⌉₊ : ℝ) - L n) f (𝓝 0) := by
    have h := (near.mono_left le).add ((unit_zero.mono_left (le.trans sub)).const_mul ε)
    rw [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [row] with n live
    rw [trial_gap live.1 live.2, move]
  have price : Tendsto (fun n => excess ⊤ (L n) / (q n * unitScale n)) f (𝓝 0) := by
    have err := sharp_additive.tendsto_div_nhds_zero.comp (trial_grows grow row)
    have h := (err.add ((dist.rpow_const (p := (2 / 5 : ℝ)) (Or.inr (by norm_num))).const_mul
      Sharp.coefficient)).mul ((trial_ratio grow row).rpow_const (p := (3 / 5 : ℝ))
        (Or.inl one_ne_zero))
    rw [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0), mul_zero, add_zero, zero_mul] at h
    apply h.congr'
    filter_upwards [row, grow.eventually (eventually_gt_atTop 0)] with n live hn
    have pl := (Nat.cast_nonneg _).trans_lt live.1
    rw [Function.comp_apply, area_unit hn, Real.div_rpow pl.le hn.le]
    field_simp
    ring
  filter_upwards [bad, feasible grow pos row move price (by positivity)]
    with n h ok using h (sub_le_comm.mp ok)

theorem near_error (sub : l ≤ atTop) (near : Tendsto gap l (𝓝 0)) :
    (fun n => q n - side ⊤ n - sideCorrection n) =o[l] unitScale := by
  apply IsLittleO.of_bound
  intro ε pe
  have lim := (near.rpow_const (p := (2 / 5 : ℝ)) (Or.inr (by norm_num))).const_mul
    (Sharp.coefficient / 2)
  rw [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0), mul_zero] at lim
  filter_upwards [near_upper sub near pe, lim.eventually_le_const pe,
    (q_grows.mono_left sub).eventually (eventually_gt_atTop 0)] with n hi small hn
  have lo : sideCorrection n ≤ ε * unitScale n := by
    apply (min_le_right ..).trans
    rw [scale, mul_left_comm, mul_comm ε]
    exact mul_le_mul_of_nonneg_left small (unit_pos hn).le
  rw [Real.norm_of_nonneg (unit_pos hn).le, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hi, lo, correction_nonneg hn, (within_row n).1]

theorem far_error (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop) :
    (fun n => q n - side ⊤ n - sideCorrection n) =o[l] unitScale := by
  refine (relative grow apart).isLittleO.trans_isBigO ?_
  apply IsBigO.of_bound (Sharp.coefficient / 2)
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n h
  rw [Real.norm_of_nonneg (unit_pos h).le, Real.norm_of_nonneg (correction_nonneg h)]
  exact (min_le_right ..).trans
    (mul_le_mul_of_nonneg_left (scale_le _) (half_pos Sharp.coefficient_pos).le)

end Inverse

open Inverse

/-- The area-side shortfall, uniformly over every count including perfect
squares. Split at a vanishing gap above the relative transition. -/
theorem side_additive :
    (fun n : ℕ => √(n : ℝ) - side ⊤ n - sideCorrection n) =o[atTop]
      (fun n : ℕ => √(n : ℝ) ^ (-(2 / 5) : ℝ)) := by
  let s := {n : ℕ | gap n ≤ q n ^ (-(1 / 4) : ℝ)}
  have near : Tendsto gap (atTop ⊓ 𝓟 s) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (q_grows.mono_left inf_le_left))
    · exact Eventually.of_forall fun n => (gap_pos n).le
    exact (eventually_mem_principal s).filter_mono inf_le_right
  have grow := q_grows.mono_left (inf_le_left (b := 𝓟 sᶜ))
  have far : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) (atTop ⊓ 𝓟 sᶜ) atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < -(1 / 4) + 3 / 7)).comp grow)
    filter_upwards [grow.eventually (eventually_gt_atTop 0),
      (eventually_mem_principal sᶜ).filter_mono inf_le_right] with n hn h
    rw [Function.comp_apply, Real.rpow_add hn]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  apply IsLittleO.of_bound
  intro ε pe
  filter_upwards [eventually_inf_principal.mp ((near_error inf_le_left near).def pe),
    eventually_inf_principal.mp ((far_error grow far).def pe)] with n lo hi
  exact (em (n ∈ s)).elim lo hi

end SquarePacking.SquareCovering
