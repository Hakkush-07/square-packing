module

public import SquarePacking.WastedSpace.Staircase.Populations
import Mathlib.Tactic.Linarith

/-! # Keeping the outer stacks below the endpoint -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Staircase Set

private theorem shallow {v h : ℝ} (hv : 4000000 ≤ v)
    (lo : 5 * v ^ 4 ≤ h) (hi : h ≤ 6 * v ^ 4) :
    ∃ (f : Frame) (n : ℕ), h * f.D = n + f.t ∧ 1 / 2 ≤ f.t * v ^ 2 ∧
      f.t * v ^ 2 ≤ 99 / 100 ∧ |f.β| ≤ f.t := by
  let n := ⌊h⌋₊ + 2
  have vp : 0 < v := by linarith
  have vv : 4000000 ≤ v ^ 2 := by nlinarith
  have hp : 100 ≤ h := by linarith [le_self_pow₀ (by linarith : 1 ≤ v) (n := 4) (by decide)]
  have hpos : 0 ≤ h := by linarith
  have nl : h + 1 ≤ n := by unfold n; push_cast; linarith [Nat.lt_floor_add_one h]
  have nh : (n : ℝ) ≤ h + 2 := by
    unfold n; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ h)]
  let G (u : ℝ) := h ^ 2 * (v ^ 4 + u ^ 2) - (n * v ^ 2 + u) ^ 2
  have left : G (1 / 2) ≤ 0 := by
    have a : (h + 1) * v ^ 2 ≤ n * v ^ 2 + 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_right nl (sq_nonneg v)]
    unfold G
    linarith only [pow_le_pow_left₀ (by positivity) a 2,
      mul_le_mul_of_nonneg_right hi hpos, mul_nonneg hpos (pow_nonneg vp.le 4),
      pow_nonneg vp.le 4]
  have right : 0 ≤ G (99 / 100) := by
    have a : (n : ℝ) * v ^ 2 + 99 / 100 ≤ (h + 21 / 10) * v ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right nh (sq_nonneg v)]
    unfold G
    linarith only [pow_le_pow_left₀ (by positivity) a 2,
      mul_le_mul_of_nonneg_right lo (by linarith : 0 ≤ h),
      mul_le_mul_of_nonneg_right hp (pow_nonneg vp.le 4), pow_nonneg vp.le 4]
  obtain ⟨u, ⟨l, r⟩, eq⟩ := intermediate_value_Icc
    (by norm_num : (1 / 2 : ℝ) ≤ 99 / 100)
    (show ContinuousOn G (Icc (1 / 2) (99 / 100)) by unfold G; fun_prop)
    (show (0 : ℝ) ∈ Icc (G (1 / 2)) (G (99 / 100)) from ⟨left, right⟩)
  let t := u / v ^ 2
  have tp : 0 < t := div_pos (by linarith) (by positivity)
  have ts : t ≤ 1 / 1000000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have e : t * v ^ 2 = u := div_mul_cancel₀ _ (by positivity)
  have id : h ^ 2 * (1 + t ^ 2) = (n + t) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 vp.ne')
    unfold G at eq
    rw [← e] at eq
    linarith only [eq]
  obtain ⟨f, ft, height, ang, _⟩ :=
    principal_frame_of_slope tp ts (by linarith) id
  refine ⟨f, n, height, by rwa [ft, e], by rwa [ft, e], ?_⟩
  rw [ang, abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr f.ht.le)]
  exact Real.arctan_le_self f.ht.le

/-- The annulus costs at most 2402 v³. Apart from at most 220 v⁶ tiles,
all its tiles have inclination strictly below v⁻². -/
theorem outer {v : ℝ} (hv : 4000000 ≤ v) :
    ∃ (k : ℕ) (β γ : ℝ), v ^ 5 / 2 ≤ k ∧ |β| < 1 / v ^ 2 ∧
      ∀ {A : Set ℝ} {p : ℝ → ℝ} {b : ℝ}, 0 ∈ A → β ∈ A → γ ∈ A →
      Supplies A (box k k) (k ^ 2 - b) p →
      Supplies A (box (v ^ 5) (v ^ 5)) ((v ^ 5) ^ 2 - (b + 2402 * v ^ 3))
        (p + atAngle β ((v ^ 5) ^ 2 - k ^ 2 - 220 * v ^ 6)) := by
  have vp : 0 < v := by linarith
  have v1 : 1 ≤ v := by linarith
  have v2 : 1 ≤ v ^ 2 := one_le_pow₀ v1
  have v4 : 1 ≤ v ^ 4 := one_le_pow₀ v1
  have room : 100 * v ^ 4 ≤ v ^ 5 := by
    linarith only [mul_le_mul_of_nonneg_right hv (pow_nonneg vp.le 4), pow_nonneg vp.le 4]
  obtain ⟨k, h, split, lo, hi⟩ := core_exists (x := Real.sqrt (5 * v ^ 4))
    (L := v ^ 5) (by rw [Real.sq_sqrt (by positivity)]; linarith)
  rw [Real.sq_sqrt (by positivity)] at lo hi
  have hh : h ≤ 6 * v ^ 4 := by linarith
  have hp : 0 ≤ h := by linarith
  obtain ⟨f, n, height, tl, tu, beta⟩ := shallow hv lo hh
  have mx : (f.m : ℝ) ≤ 3 * v ^ 2 := by
    apply le_of_mul_le_mul_left _ f.ht
    linarith [f.mhi, f.psmall]
  have pv : f.p * v ≤ 3 / 2 := by
    have sq : (f.p * v) ^ 2 ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_right
        (by linarith [f.psq, sq_nonneg f.t] : f.p ^ 2 ≤ 2 * f.t) (sq_nonneg v), tu]
    nlinarith
  have e : 11 * (f.m : ℝ) ^ 2 * f.p + 50 * h * f.p ≤ 600 * v ^ 3 := by
    apply le_of_mul_le_mul_right _ vp
    linarith only [mul_le_mul (pow_le_pow_left₀ (by positivity) mx 2) pv
      (mul_nonneg f.pnn vp.le) (sq_nonneg _), mul_le_mul hh pv (mul_nonneg f.pnn vp.le)
      (by positivity), v4]
  have dt : v ^ 5 * f.t ≤ v ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right tu (pow_nonneg vp.le 3), pow_nonneg vp.le 3]
  have narrow : 2 * (f.w + 1) + f.t * h ≤ 16 * v ^ 2 := by
    linarith only [f.whi, f.psmall, mx, v2, mul_le_mul_of_nonneg_left hh f.ht.le,
      mul_le_mul_of_nonneg_right tu (sq_nonneg v)]
  have vv : 2 * v ^ 2 ≤ v ^ 4 := by
    linarith [mul_le_mul_of_nonneg_right (show 2 ≤ v ^ 2 by nlinarith) (sq_nonneg v)]
  refine ⟨k, f.β, f.γ, by linarith, (lt_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right beta (sq_nonneg v)]
  intro A p b zero stack other core
  have sub : f.angles ⊆ A :=
    insert_subset zero (insert_subset stack (singleton_subset_iff.mpr other))
  have ends (W : ℝ) (hw : W ∈ Icc f.w (f.w + 1)) :
      Fits A (f.trapezoid W h) (f.area W h - 600 * v ^ 3) := by
    obtain ⟨N, g, hn, ha, hu, hd, hc⟩ := f.end_fits hw (by linarith : 2 * f.m ≤ h)
    exact ⟨N, g, by linarith, fun i => sub (ha i), hu, hd, hc⟩
  have full := f.square_with_counts stack core height split
    (by linarith [f.wlo, f.mlarge, f.pp]) hp (by linarith) ends
  apply full.lower (by linarith) (add_le_add le_rfl (atAngle_mono _ ?_))
  linarith only [dt, mul_le_mul narrow hh hp (by positivity),
    pow_le_pow_right₀ v1 (by decide : 3 ≤ 6), pow_nonneg vp.le 6]

end SquarePacking.WastedSpace.TailProfiles
