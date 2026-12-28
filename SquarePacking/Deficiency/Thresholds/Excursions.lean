module

public import SquarePacking.Deficiency.Thresholds.Growth
public import SquarePacking.Deficiency.Steps.Envelope
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

/-! # Excursions above the tail minimum

The preceding last failure is at most one threshold gap away. The ordinary
join suffices for the limiting result. Only the sharper finite estimate
uses the corner and column tests.
-/

@[expose] public section
noncomputable section

open Filter Topology Asymptotics

namespace SquarePacking.Deficiency.Thresholds

def gap (d : ℕ) : ℕ := deletionThreshold (d + 1) - deletionThreshold d

def stepRatio (d : ℕ) : ℝ := deletionThreshold (d + 1) / (deletionThreshold d : ℝ)

theorem bracket {k : ℕ} (hk : 1 ≤ k) :
    deletionThreshold (tailMinimum k) ≤ k ∧ k < deletionThreshold (tailMinimum k + 1) :=
  ⟨(inverse hk).mpr le_rfl, lt_of_not_ge fun le =>
    (Nat.not_succ_le_self _) ((inverse hk).mp le)⟩

private theorem distance {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ tailMinimum k) :
    let i := deletionThreshold (tailMinimum k) - 1
    1 ≤ i ∧ i < k ∧ k - i ≤ gap (tailMinimum k) ∧ packingDeficiency i ≤ tailMinimum k := by
  obtain ⟨le, lt⟩ := bracket hk
  obtain ⟨pos, fail⟩ := (last_failure hd).1
  unfold gap
  exact ⟨pos, by omega, by omega, fail⟩

/-- A uniform estimate using only the join. No monotonicity of D is needed. -/
theorem excursion {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ tailMinimum k) :
    ∃ r, 1 ≤ r ∧ r ≤ gap (tailMinimum k) ∧
      cStar k ≤ tailMinimum k + packingDeficiency r := by
  obtain ⟨hi, lt, bound, fail⟩ := distance hk hd
  have h := Coefficients.join hi (Nat.sub_pos_of_lt lt)
  rw [Nat.add_sub_of_le lt.le, packingDeficiency_eq_cStar_add_one hk] at h
  exact ⟨_, Nat.sub_pos_of_lt lt, bound, by omega⟩

/-- The sharper finite estimate with the reusable corner. -/
theorem excursion_envelope (ct : Steps.CornerTest) (bt : Steps.ChainTest)
    {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ tailMinimum k) :
    let t := k - deletionThreshold (tailMinimum k) + 2
    2 ≤ t ∧ t ≤ gap (tailMinimum k) + 1 ∧
      cStar k + 1 ≤ tailMinimum k + Steps.envelope t ∧
      Steps.envelope t ≤ packingDeficiency t := by
  obtain ⟨hi, lt, bound, fail⟩ := distance hk hd
  have h := Steps.steps ct bt hi (Nat.sub_pos_of_lt lt)
  rw [Nat.add_sub_of_le lt.le, show k - (deletionThreshold (tailMinimum k) - 1) + 1 =
    k - deletionThreshold (tailMinimum k) + 2 by omega] at h
  rw [packingDeficiency_eq_cStar_add_one hi] at fail
  exact ⟨by omega, by omega, by omega, (Steps.gap ct bt (by omega)).1⟩

/-- Enlarge the eventual construction constant to cover the finite initial segment. -/
private theorem uniform_upper :
    ∃ B > (0 : ℝ), ∀ r : ℕ, 1 ≤ r → (packingDeficiency r : ℝ) ≤ B * (r : ℝ) ^ (3 / 8 : ℝ) := by
  let N : ℕ := 10000 ^ 8
  refine ⟨max 18000 ((N : ℝ) ^ 2), by positivity, ?_⟩
  intro r hr
  rcases le_total N r with h | h
  · exact (packingDeficiency_three_eighths_upper h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have le : packingDeficiency r ≤ N ^ 2 :=
    (Nat.sub_le ..).trans (Nat.pow_le_pow_left h _)
  have real : (packingDeficiency r : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast le
  exact (real.trans (le_max_right ..)).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)))

/-- The absolute excursion is at most a constant times the gap to the
three-eighths power. This estimate also covers a gap of one. -/
theorem excursion_bound :
    ∃ B > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → 1 ≤ tailMinimum k →
      (cStar k : ℝ) - tailMinimum k ≤ B * (gap (tailMinimum k) : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨B, hB, upper⟩ := uniform_upper
  refine ⟨B, hB, fun k hk hd => ?_⟩
  obtain ⟨r, hr, le, h⟩ := excursion hk hd
  have cost : (cStar k : ℝ) ≤ tailMinimum k + (packingDeficiency r : ℝ) := by exact_mod_cast h
  exact ((sub_le_iff_le_add'.mpr cost).trans (upper r hr)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr le) (by norm_num)) hB.le)

theorem stepRatio_sub_one (d : ℕ) :
    stepRatio d - 1 = (gap d : ℝ) / deletionThreshold d := by
  have pos : (0 : ℝ) < deletionThreshold d := by exact_mod_cast (spec d).1
  rw [stepRatio, gap, Nat.cast_sub (monotone (Nat.le_succ d)), sub_div, div_self pos.ne']

/-- Small relative gaps suffice to recover cStar from its tail minimum. -/
theorem excursion_vanishes (ratio : Tendsto stepRatio atTop (𝓝 1)) :
    Tendsto (fun k => gridRatio k - tailRatio k) atTop (𝓝 0) := by
  obtain ⟨B, hB, upper⟩ := excursion_bound
  have small : Tendsto (fun k => stepRatio (tailMinimum k) - 1) atTop (𝓝 0) := by
    simpa using (ratio.comp tendsto_tail).sub_const 1
  have limit : Tendsto (fun k => B * (stepRatio (tailMinimum k) - 1) ^ (3 / 8 : ℝ))
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (3 / 8 : ℝ) ≠ 0)] using
      (small.rpow_const (p := 3 / 8) (Or.inr (by norm_num))).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
    (Eventually.of_forall fun k => sub_nonneg.mpr (tail_le_grid k)) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_tail.eventually (eventually_ge_atTop 1)]
    with k hk hd
  have pos : (0 : ℝ) < deletionThreshold (tailMinimum k) := by exact_mod_cast (spec _).1
  rw [gridRatio, tailRatio, ← sub_div, stepRatio_sub_one]
  calc
    _ ≤ B * (gap (tailMinimum k) : ℝ) ^ (3 / 8 : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ) :=
      div_le_div_of_nonneg_right (upper k hk hd) (by positivity)
    _ = B * ((gap (tailMinimum k) : ℝ) / k) ^ (3 / 8 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity), mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by positivity) pos
        (Nat.cast_le.mpr (bracket hk).1)) (by norm_num)) hB.le

theorem excursion_isLittleO (ratio : Tendsto stepRatio atTop (𝓝 1)) :
    (fun k : ℕ => (cStar k : ℝ) - tailMinimum k) =o[atTop] (fun k => (k : ℝ) ^ (3 / 8 : ℝ)) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have : 0 < (k : ℝ) := by exact_mod_cast hk
    exact fun h => False.elim ((by positivity : 0 < (k : ℝ) ^ (3 / 8 : ℝ)).ne' h)
  simpa only [sub_div, gridRatio, tailRatio] using excursion_vanishes ratio

end SquarePacking.Deficiency.Thresholds
