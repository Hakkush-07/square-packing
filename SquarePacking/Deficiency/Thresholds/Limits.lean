module

public import SquarePacking.Deficiency.Thresholds.Endpoints
public import SquarePacking.Deficiency.Thresholds.Excursions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Equivalent limit problems and all intermediate limit points

The reverse implication uses the ordinary join to control excursions.
Neither implication assumes that cStar is monotone.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace SquarePacking.Deficiency.Thresholds

private def factor (d : ℕ) : ℝ := (1 + 1 / (d : ℝ)) ^ (8 / 3 : ℝ)

private theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ => 1 + 1 / (d : ℝ)) atTop (𝓝 1) := by
    simpa using (reciprocal_power (p := 1) zero_lt_one).const_add 1
  have lim := h.rpow_const (p := 8 / 3) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at lim
  exact lim

private theorem step_identity {d : ℕ} (hd : 1 ≤ d) :
    normalized d * stepRatio d = normalized (d + 1) * factor d := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have pos' : (0 : ℝ) < deletionThreshold d := by exact_mod_cast (spec d).1
  have eq : 1 + 1 / (d : ℝ) = ((d + 1 : ℕ) : ℝ) / d := by
    rw [Nat.cast_add_one, add_div, div_self pos.ne']
  unfold normalized stepRatio factor
  rw [eq, Real.div_rpow (by positivity) (by positivity)]
  field_simp

theorem stepRatio_tendsto {b : ℝ} (hb : 0 < b) (h : Tendsto normalized atTop (𝓝 b)) :
    Tendsto stepRatio atTop (𝓝 1) := by
  have lim := ((h.comp (tendsto_add_atTop_nat 1)).mul factor_limit).div h hb.ne'
  rw [mul_one, div_self hb.ne'] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1, h.eventually (lt_mem_nhds hb)] with d hd pos
  change normalized (d + 1) * factor d / normalized d = stepRatio d
  rw [← step_identity hd, mul_div_cancel_left₀ _ pos.ne']

/-- The two normalized sequences converge together, with reciprocal powers
as their limits. The theorem does not assert that either limit exists. -/
theorem tendsto_iff {a : ℝ} (ha : 0 < a) :
    Tendsto gridRatio atTop (𝓝 a) ↔ Tendsto normalized atTop (𝓝 (a ^ (-(8 / 3) : ℝ))) := by
  constructor
  · intro h
    have upper := limsup_le_limsup (Eventually.of_forall tail_le_grid)
      tail_lower.isCoboundedUnder_le h.isBoundedUnder_le
    have eq : limsup tailRatio atTop = a := by
      have lower := liminf_le_limsup tail_upper tail_lower
      rw [tail_liminf, h.liminf_eq] at lower
      exact le_antisymm (upper.trans_eq h.limsup_eq) lower
    exact tendsto_of_liminf_eq_limsup (by rw [normalized_liminf, eq])
      (by rw [normalized_limsup, h.liminf_eq]) normalized_upper normalized_lower
  · intro h
    have lo := (Real.rpow_left_inj grid_liminf_pos.le ha.le (by norm_num :
      -(8 / 3 : ℝ) ≠ 0)).mp (normalized_limsup.symm.trans h.limsup_eq)
    have hi := (Real.rpow_left_inj tail_limsup_pos.le ha.le (by norm_num :
      -(8 / 3 : ℝ) ≠ 0)).mp (normalized_liminf.symm.trans h.liminf_eq)
    have tail := tendsto_of_liminf_eq_limsup (tail_liminf.trans lo) hi tail_upper tail_lower
    have loss := excursion_vanishes (stepRatio_tendsto (by positivity) h)
    simpa using loss.add tail

/-- Only downward changes need to be small, since K is nondecreasing. -/
private theorem small_drops {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, normalized d < normalized (d + 1) + ε := by
  obtain ⟨_, b, _, _, bounds⟩ := normalized_bounds
  have lim : Tendsto (fun d => b * (factor d - 1)) atTop (𝓝 0) := by
    simpa using (factor_limit.sub_const 1).const_mul b
  filter_upwards [eventually_ge_atTop 1, (tendsto_add_atTop_nat 1).eventually bounds,
    lim.eventually (gt_mem_nhds hε)] with d hd h lt
  have pos : 0 ≤ normalized d := by unfold normalized; positivity
  have ratio : 1 ≤ stepRatio d := by
    rw [← sub_nonneg, stepRatio_sub_one]
    positivity
  have le := (le_mul_of_one_le_right pos ratio).trans_eq (step_identity hd)
  have factor_ge : 1 ≤ factor d := Real.one_le_rpow (le_add_of_nonneg_right (by positivity))
    (by norm_num)
  have bound : normalized (d + 1) * (factor d - 1) ≤ b * (factor d - 1) :=
    mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr factor_ge)
  linarith

/-- Every intermediate value is approached at arbitrarily late downward crossings. -/
theorem limit_points :
    {b | MapClusterPt b atTop normalized} =
      Set.Icc (liminf normalized atTop) (limsup normalized atTop) := by
  ext b
  change MapClusterPt b atTop normalized ↔ _ ∧ _
  refine ⟨fun h => ⟨h.liminf_le normalized_lower, h.le_limsup normalized_upper⟩, ?_⟩
  rintro ⟨hl, hu⟩
  rcases hl.eq_or_lt with rfl | hl
  · exact MapClusterPt.liminf normalized_upper.isCoboundedUnder_ge normalized_lower
  rcases hu.eq_or_lt with rfl | hu
  · exact MapClusterPt.limsup normalized_lower.isCoboundedUnder_le normalized_upper
  have lo := frequently_lt_of_liminf_lt normalized_upper.isCoboundedUnder_ge hl
  have hi := frequently_lt_of_lt_limsup normalized_lower.isCoboundedUnder_le hu
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := eventually_atTop.mp (small_drops hε)
  obtain ⟨i, hiK, high⟩ := frequently_atTop.mp hi (max K N)
  have below : ∃ j : ℕ, i ≤ j ∧ normalized j < b := frequently_atTop.mp lo i
  have first := Nat.find_spec below
  have lt : i < Nat.find below :=
    lt_of_le_of_ne first.1 fun eq => by rw [← eq] at first; exact high.asymm first.2
  have prev : b ≤ normalized (Nat.find below - 1) := le_of_not_gt fun h =>
    Nat.find_min below (m := Nat.find below - 1) (by omega) ⟨by omega, h⟩
  have step := hK (Nat.find below - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at step
  refine ⟨Nat.find below, by omega, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr first.2)]
  linarith

/-- The same equivalence in terms of D(k), the first successful deletion count. -/
theorem tendsto_deficiency_iff {a : ℝ} (ha : 0 < a) :
    Tendsto Coefficients.normalized atTop (𝓝 a) ↔
      Tendsto normalized atTop (𝓝 (a ^ (-(8 / 3) : ℝ))) := by
  rw [← tendsto_iff ha]
  have eq : Coefficients.normalized =ᶠ[atTop]
      fun k => gridRatio k + 1 / (k : ℝ) ^ (3 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Coefficients.normalized, packingDeficiency_eq_cStar_add_one hk,
      Nat.cast_add_one, add_div, gridRatio]
  have err := reciprocal_power (p := 3 / 8) (by norm_num)
  constructor
  · intro h
    simpa using (h.congr' eq).sub err
  · intro h
    rw [tendsto_congr' eq]
    simpa using h.add err

end SquarePacking.Deficiency.Thresholds
