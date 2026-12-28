module

public import SquarePacking.Deficiency.Thresholds.Limits
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Large additive gaps between successive thresholds

Compare the increments of K with the tangent to x^(8/3). The limsup is
extended-real because we have no uniform upper bound at the gap scale.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace SquarePacking.Deficiency.Thresholds

def gapRatio (d : ℕ) : ℝ := gap d / (d : ℝ) ^ (5 / 3 : ℝ)

private theorem tangent {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (8 / 3 : ℝ) + 8 / 3 * (d : ℝ) ^ (5 / 3 : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) ^ (8 / 3 : ℝ) := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h := one_add_mul_self_le_rpow_one_add
    (show (-1 : ℝ) ≤ 1 / d by linarith [show (0 : ℝ) ≤ 1 / d by positivity])
    (by norm_num : (1 : ℝ) ≤ 8 / 3)
  rw [show (5 / 3 : ℝ) = 8 / 3 - 1 by norm_num, Real.rpow_sub_one pos.ne']
  convert mul_le_mul_of_nonneg_right h
    (show 0 ≤ (d : ℝ) ^ (8 / 3 : ℝ) by positivity) using 1
  · ring
  · rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_add_one]
    congr 1
    field_simp

/-- An eventual upper bound for normalized gaps also bounds the upper
limit of the normalized thresholds, with the factor 8/3. -/
theorem of_gap_upper {a : ℝ} (h : ∀ᶠ d in atTop, gapRatio d ≤ a) :
    8 / 3 * limsup normalized atTop ≤ a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have ha : 0 ≤ a := le_trans (by unfold gapRatio; positivity) (hN N le_rfl).1
  let C := 8 / 3 * (deletionThreshold N : ℝ)
  have bound (d : ℕ) (hd : N ≤ d) :
      8 / 3 * (deletionThreshold d : ℝ) ≤ C + a * (d : ℝ) ^ (8 / 3 : ℝ) := by
    induction d, hd using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ d hd ih =>
      obtain ⟨small, pos⟩ := hN d hd
      have pos' : (0 : ℝ) < d := by exact_mod_cast pos
      unfold gapRatio gap at small
      rw [Nat.cast_sub (monotone (Nat.le_succ d)), div_le_iff₀ (by positivity)] at small
      have step := mul_le_mul_of_nonneg_left (tangent pos) ha
      linarith
  obtain ⟨f, hf, ft⟩ := exists_seq_tendsto_limsup
    normalized_lower.isCoboundedUnder_le normalized_upper
  have err := ((reciprocal_power (p := 8 / 3) (by norm_num)).comp ft).const_mul C
  have lim := err.add_const a
  rw [mul_zero, zero_add] at lim
  apply le_of_tendsto_of_tendsto (hf.const_mul (8 / 3)) lim
  filter_upwards [ft.eventually (eventually_ge_atTop N)] with n hn
  have pos : 0 < (f n : ℝ) := by exact_mod_cast (hN _ hn).2
  simp only [Function.comp_apply, normalized, ← mul_div_assoc, mul_one]
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  exact bound _ hn

/-- Every smaller coefficient is exceeded at arbitrarily large indices. -/
theorem large_gaps {a : ℝ} (ha : a < 8 / 3 * limsup normalized atTop) :
    ∃ᶠ d in atTop, a < gapRatio d := by
  change ¬ ∀ᶠ d in atTop, ¬ a < gapRatio d
  exact fun h => ha.not_ge (of_gap_upper (h.mono fun _ hd => le_of_not_gt hd))

theorem gap_limsup :
    ((8 / 3 * limsup normalized atTop : ℝ) : EReal) ≤
      limsup (fun d => (gapRatio d : EReal)) atTop := by
  rw [le_limsup_iff]
  intro x hx
  obtain ⟨a, hxa, ha⟩ := EReal.exists_between_coe_real hx
  exact (large_gaps (EReal.coe_lt_coe_iff.mp ha)).mono fun _ h =>
    hxa.trans (EReal.coe_lt_coe_iff.mpr h)

end SquarePacking.Deficiency.Thresholds
