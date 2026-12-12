module

public import SquarePacking.Piercing.Planar.Triangle.Bounds
public import SquarePacking.Piercing.Planar.Triangle.Truncate.Average

/-! # Mean overlap of a long acute triangle

When 4A ≥ c(1 + √(c²−1)/2), apply the pointwise estimate with the same
coefficient q = √(c²−1)/2 for each of the three sides. This is large
enough for the mean correction on every side to be nonnegative.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open Real Truncate

private theorem acute_with_correction (T : Face) (h : T.c ^ 2 < T.a ^ 2 + T.b ^ 2)
    (hc : 0 < T.c) {q : ℝ} (hq : q ≤ 1) (hA : T.c * (1 + q) ≤ 4 * T.A) (θ : ℝ) :
    1 - 2 * T.A + (∑ i, correction q (T.u θ i) (T.v θ i)) ≤ T.contribution θ := by
  obtain ⟨i, hi⟩ := T.u_balance θ
  obtain ⟨j, hj⟩ := T.v_balance θ
  have hw : T.width θ = T.u θ i := by unfold Face.width; linarith only [hi]
  have hh : T.spanY θ = T.v θ j := by unfold Face.spanY; linarith only [hj]
  have hw' : T.width θ ≤ T.c := by
    rw [hw, Face.u]
    exact (mul_le_of_le_one_right (T.side_nonneg i) (abs_cos_le_one _)).trans (T.side_le i)
  have hh' : T.spanY θ ≤ T.c := by
    rw [hh, Face.v]
    exact (mul_le_of_le_one_right (T.side_nonneg j) (abs_sin_le_one _)).trans (T.side_le j)
  have box := area_le_box (T.u_nonneg θ) (T.v_nonneg θ) (T.u_balance θ)
    (T.v_balance θ) (T.projections_heron θ)
  have raw := acute_untruncated (T.u_nonneg θ) (T.v_nonneg θ) (T.u_balance θ)
    (T.v_balance θ) (T.projections_heron θ) T.pos (T.acute_angles h θ)
  exact pointwise (T.u_nonneg θ) (T.v_nonneg θ) ⟨i, hw⟩ ⟨j, hh⟩ hc hw' hh' hq hA box raw

theorem acute_mean_ge (T : Face) (h : T.c ^ 2 < T.a ^ 2 + T.b ^ 2)
    (hc : 1 < T.c) (hc' : T.c ≤ √2) (hA : T.c * (1 + √(T.c ^ 2 - 1) / 2) ≤ 4 * T.A) :
    1 - 2 * T.A ≤ T.S := by
  let q := √(T.c ^ 2 - 1) / 2
  have hq : q ≤ 1 := by
    have h₂ := pow_le_pow_left₀ T.c_nonneg hc' 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h₂
    unfold q
    rw [div_le_iff₀ (by norm_num), sqrt_le_iff]
    exact ⟨by norm_num, by linarith only [h₂]⟩
  let f (i : Fin 3) (θ : ℝ) := correction q (T.u θ i) (T.v θ i)
  have cont (i) : Continuous (f i) := by
    unfold f correction credit excess Face.u Face.v
    fun_prop
  have nonneg (i) : 0 ≤ mean (f i) := by
    have hs : √(T.side i ^ 2 - 1) / 2 ≤ q := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact sqrt_le_sqrt
        (sub_le_sub_right (pow_le_pow_left₀ (T.side_nonneg i) (T.side_le i) 2) 1)
    exact mean_correction (T.side_nonneg i) ((T.side_le i).trans hc') hs (T.angle i)
  have hs : Continuous fun θ => ∑ i, f i θ := by fun_prop
  have he : mean (fun θ => (1 - 2 * T.A) + ∑ i, f i θ) = 1 - 2 * T.A + ∑ i, mean (f i) := by
    rw [← mean_sum f cont]
    unfold mean
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hs.intervalIntegrable _ _), mul_add]
    exact congrArg (fun x => x + mean (fun θ => ∑ i, f i θ)) (mean_const (1 - 2 * T.A))
  rw [← T.mean_contribution]
  refine le_trans ?_ (mean_mono (continuous_const.add hs) T.contribution_continuous
    (acute_with_correction T h (zero_lt_one.trans hc) hq hA))
  change 1 - 2 * T.A ≤ mean (fun θ => (1 - 2 * T.A) + ∑ i, f i θ)
  rw [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => nonneg i))

end SquarePacking.Piercing.Planar
