module

public import SquarePacking.WastedSpace.Staircase.TailBand
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Prescribing a stack count up to an additive error -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Staircase Set

/-- A height between u/s and 6u/s. The unused part of the integer
height is at most the inclination s². -/
private theorem dimensions {s u : ℝ} (sp : 0 < s) (su : s ≤ 1 / 2000)
    (up : 0 < u) (large : 1 ≤ u * s ^ 3) :
    ∃ (f : Frame) (H n : ℕ) (h : ℝ), f.β = -(s ^ 2) ∧ h * f.D = n + f.t ∧
      u ≤ h * s ∧ h ≤ H ∧ H * s ≤ 6 * u ∧ H - h ≤ s ^ 2 ∧
      f.t ≤ 2 * s ^ 2 ∧ f.m * s ^ 2 ≤ 2 ∧ f.p ≤ 2 * s := by
  obtain ⟨f, beta, tu, _, du, _, ps, _⟩ := small_frame sp su
  have ss : s ^ 2 ≤ 1 / 4000000 := by nlinarith
  have tl : s ^ 2 ≤ f.t := by
    have eq : Real.tan (s ^ 2) = f.t := by
      rw [← neg_neg (s ^ 2), ← beta, Real.tan_neg, Real.tan_eq_sin_div_cos, f.sin_eq]
      change -(-f.t * f.C / f.C) = f.t
      field_simp [f.Cp.ne']
    exact (Real.le_tan (sq_nonneg _) (by linarith [Real.pi_gt_three])).trans_eq eq
  have ms : f.m * s ^ 2 ≤ 2 := by
    linarith [f.mhi, f.psmall, mul_le_mul_of_nonneg_left tl (Nat.cast_nonneg (α := ℝ) f.m)]
  have low : 4 / 5 ≤ f.C ^ 2 := by nlinarith [sq_nonneg (f.C - 1)]
  have dl : s ^ 4 / 3 ≤ 1 - f.C := by
    linarith only [mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) tl 2) low
      (by norm_num) (sq_nonneg _), f.Csq, sq_nonneg (1 - f.C), pow_nonneg sp.le 4]
  have size : 1 ≤ (1 - f.C) * (3 * u / s) := by
    rw [← mul_div_assoc, le_div_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_right dl up.le,
      mul_le_mul_of_nonneg_right large sp.le]
  obtain ⟨H, n, h, eq, hl, hh, hi, gap⟩ := rounded_height (mul_pos f.ht f.Cp).le
    (show f.t * f.C ≤ 1 / 2 by linarith [mul_le_of_le_one_right f.ht.le f.Cle, f.small])
    (by linarith [pow_pos sp 4] : 0 < 1 - f.C) (by linarith) size
  have ht : h * f.D = n + f.t := by
    rw [show h = (n + f.t) * f.C by linarith only [eq], mul_assoc, f.CD, mul_one]
  rw [← mul_div_assoc] at hi
  exact ⟨f, H, n, h, beta, ht,
    by linarith only [(div_le_iff₀ sp).mp ((div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hl)],
    hh, by linarith only [(le_div_iff₀ sp).mp hi], gap.le.trans du, tu, ms, ps⟩

/-- For target Z and budget u, round the width down after choosing
the integer height. Both the rounding loss and all non-stack tiles
are absorbed by 200u², uniformly over the inclination. -/
theorem patch {s u Z : ℝ} (sp : 0 < s) (su : s ≤ 1 / 2000)
    (up : 0 < u) (large : 1 ≤ u * s ^ 3)
    (lo : 200 * u ^ 2 ≤ Z) (hi : Z * s ^ 3 ≤ u ^ 2) :
    ∃ (B H : ℕ) (γ : ℝ), (B : ℝ) * u ≤ Z * s ∧ H * s ≤ 6 * u ∧
      ∀ {A : Set ℝ}, 0 ∈ A → -(s ^ 2) ∈ A → γ ∈ A →
      Supplies A (box B H) (B * (H : ℝ) - 1400 * u)
        (atAngle (-(s ^ 2)) (Z - 200 * u ^ 2) + atAngle 0 (B * (H : ℝ) - Z)) := by
  obtain ⟨f, H, n, h, beta, height, hl, hh, hu, gap, tu, ms, ps⟩ :=
    dimensions sp su up large
  have s1 : s ≤ 1 := by linarith
  have us : 1 ≤ u * s := large.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one sp.le s1 (by decide)) up.le)
  have u1 : 1 ≤ u := us.trans (mul_le_of_le_one_right up.le s1)
  have hp := pos_of_mul_pos_left (up.trans_le hl) sp.le
  have hp' := hp.trans_le hh
  have hs := (mul_le_mul_of_nonneg_right hh sp.le).trans hu
  have hcap : (H : ℝ) ≤ 6 * u ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right us hp'.le,
      mul_le_mul_of_nonneg_right hu up.le]
  let B := ⌊Z / H⌋₊
  have bp := Nat.cast_nonneg (α := ℝ) B
  have bu : (B : ℝ) * H ≤ Z := (le_div_iff₀ hp').mp
    (Nat.floor_le (div_nonneg (by linarith [sq_nonneg u]) hp'.le))
  have bl : Z < (B + (1 : ℝ)) * H := (div_lt_iff₀ hp').mp (Nat.lt_floor_add_one _)
  have bz : (B : ℝ) * u ≤ Z * s := by
    linarith only [mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_right hh sp.le)) bp,
      mul_le_mul_of_nonneg_right bu sp.le]
  have bs : (B : ℝ) * s ^ 2 ≤ u := by
    apply le_of_mul_le_mul_right _ up
    linarith only [mul_le_mul_of_nonneg_right bz (sq_nonneg s), hi]
  have mw : (f.m : ℝ) ≤ 2 * u * s := by
    apply le_of_mul_le_mul_right _ (pow_pos sp 2)
    linarith only [ms, large]
  have mh : 2 * f.m ≤ h := by
    apply le_of_mul_le_mul_right _ sp
    linarith only [hl, mul_le_mul_of_nonneg_right mw sp.le,
      mul_le_mul_of_nonneg_left (by nlinarith : s ^ 2 ≤ 1 / 4) up.le]
  have width : 2 * (f.w + 1) + f.t * h ≤ 20 * u * s := by
    linarith only [mw, f.whi, f.psmall, us, mul_le_mul_of_nonneg_right tu hp.le,
      mul_le_mul_of_nonneg_right hs sp.le]
  have wide : f.t * h + 2 * f.w ≤ B := by
    apply le_of_mul_le_mul_right _ hp'
    linarith only [lo, bl, hcap,
      mul_le_mul_of_nonneg_right width hp'.le,
      mul_le_mul_of_nonneg_left hu up.le, sq_nonneg u, hp']
  have fee : 11 * (f.m : ℝ) ^ 2 * f.p + 50 * h * f.p ≤ 688 * u := by
    have z : (f.m : ℝ) ^ 2 * s ≤ 4 * u := by
      apply le_of_mul_le_mul_right _ (pow_pos sp 3)
      linarith only [pow_le_pow_left₀ (by positivity) ms 2, large]
    linarith only [z, hs, mul_le_mul_of_nonneg_left ps (sq_nonneg (f.m : ℝ)),
      mul_le_mul_of_nonneg_left ps hp.le]
  refine ⟨B, H, f.γ, bz, hu, ?_⟩
  intro A zero stack other
  rw [← beta] at stack ⊢
  have sub : f.angles ⊆ A :=
    insert_subset zero (insert_subset stack (singleton_subset_iff.mpr other))
  have ends (W : ℝ) (hw : W ∈ Icc f.w (f.w + 1)) :
      Fits A (f.trapezoid W h) (f.area W h - 688 * u) := by
    obtain ⟨N, g, hn, ha, ho, hd, hc⟩ := f.end_fits hw mh
    exact ⟨N, g, by linarith, fun i => sub (ha i), ho, hd, hc⟩
  have fit := f.band_with_counts stack height (by linarith [f.wlo, f.mlarge, f.pp])
    hp.le wide ends
  have dt : B * f.t ≤ 2 * u := by linarith [mul_le_mul_of_nonneg_left tu bp]
  have strip : B * ((H : ℝ) - h) ≤ u := (mul_le_mul_of_nonneg_left gap bp).trans bs
  refine fit.mono (fun z ⟨a,b,c,d⟩ => ⟨a,b,c,d.trans_le hh⟩) (by linarith) ?_
  apply le_trans (b := atAngle f.β (Z - 200 * u ^ 2))
  · intro x
    simp only [Pi.add_apply, atAngle]
    split_ifs <;> linarith
  apply atAngle_mono
  linarith only [dt, strip, bl, hcap, mul_le_mul_of_nonneg_right width hp.le,
    mul_le_mul_of_nonneg_left hs up.le, le_self_pow₀ u1 (by decide : 2 ≠ 0), sq_nonneg u]

end SquarePacking.WastedSpace.TailProfiles
