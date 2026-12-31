module

public import SquarePacking.SquareCovering.Sharp.ProfileLower
public import SquarePacking.SquareCovering.Sharp.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp asymptotics for unrestricted square covering -/

@[expose] public section
noncomputable section

open Filter Asymptotics
open scoped Topology

namespace SquarePacking.SquareCovering

private theorem last_gap {L : ℝ} (hl : 1 ≤ L)
    (far : 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ)) :
    L ^ (-(3 / 7) : ℝ) ≤ ⌈L⌉₊ - L := by
  have hp := zero_lt_one.trans_le hl
  rw [Real.rpow_neg hp.le, ← one_div]
  exact (div_le_iff₀ (by positivity)).mpr far

/-- The lower coefficient holds uniformly down to the last transition. -/
theorem sharp_lower {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      (Sharp.coefficient - ε) * (L ^ (3 / 5 : ℝ) * (⌈L⌉₊ - L) ^ (2 / 5 : ℝ)) ≤
        excess ⊤ L := by
  let q := min 1 (ε / 62)
  have pq : 0 < q := by unfold q; positivity
  have small : 62 * q ≤ ε := by linarith [show q ≤ ε / 62 from min_le_right ..]
  filter_upwards [Sharp.last_range_lower pq (min_le_left ..), eventually_ge_atTop 1] with L h hl
  intro far
  have price := h far
  rw [profile, Profile.last hl (last_gap hl far)] at price
  have pl := zero_lt_one.trans_le hl
  have pd := sub_nonneg.mpr (Nat.le_ceil L)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [small]) (by positivity)) price

/-- Relative asymptotics when the shortfall to the next integer is large
compared with the transition scale. -/
theorem sharp_relative {α : Type*} {l : Filter α} {L : α → ℝ}
    (hl : Tendsto L l atTop)
    (apart : Tendsto (fun i => (⌈L i⌉₊ - L i) * L i ^ (3 / 7 : ℝ)) l atTop) :
    Tendsto (fun i => excess ⊤ (L i) /
      (L i ^ (3 / 5 : ℝ) * (⌈L i⌉₊ - L i) ^ (2 / 5 : ℝ))) l (𝓝 Sharp.coefficient) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have pe : 0 < (Sharp.coefficient - b) / 2 := by linarith
    filter_upwards [hl.eventually (sharp_lower pe), hl.eventually (eventually_ge_atTop 1),
      apart.eventually (eventually_ge_atTop 1)] with i low big far
    have pl := zero_lt_one.trans_le big
    have pd := (Real.rpow_pos_of_pos pl _).trans_le (last_gap big far)
    exact lt_of_lt_of_le (by linarith only [hb])
      ((le_div_iff₀ (by positivity)).mpr (low far))
  · intro b hb
    have pe : 0 < (b - Sharp.coefficient) / 2 := by linarith
    filter_upwards [sharp_upper_relative hl apart pe] with i hi
    exact hi.trans_lt (by linarith)

/-- Uniform additive asymptotics for all real sides, including integers
and the two transition regions. -/
theorem sharp_additive :
    (fun L : ℝ => excess ⊤ L -
      Sharp.coefficient * (L ^ (3 / 5 : ℝ) * (⌈L⌉₊ - L) ^ (2 / 5 : ℝ))) =o[atTop]
      (fun L : ℝ => L ^ (3 / 5 : ℝ)) := by
  apply IsLittleO.of_bound
  intro ε pe
  filter_upwards [sharp_lower pe, eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (eventually_ge_atTop (10 ^ 13 / ε))] with L low hl big
  have pl := zero_lt_one.trans_le hl
  have pd : 0 ≤ ⌈L⌉₊ - L := sub_nonneg.mpr (Nat.le_ceil L)
  have small : 10 ^ 13 * L ^ (11 / 20 : ℝ) ≤ ε * L ^ (3 / 5 : ℝ) := by
    rw [div_le_iff₀ pe] at big
    apply (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ L ^ (11 / 20 : ℝ))).trans
    rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add pl]
    norm_num
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ L ^ (3 / 5 : ℝ)), Real.norm_eq_abs, abs_le]
  refine ⟨?_, by linarith only [sharp_upper hl, small]⟩
  by_cases far : 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ)
  · have one : (⌈L⌉₊ - L) ^ (2 / 5 : ℝ) ≤ 1 :=
      Real.rpow_le_one pd (by linarith [Nat.ceil_lt_add_one pl.le]) (by norm_num)
    linarith only [low far, mul_le_mul_of_nonneg_left one
      (show 0 ≤ ε * L ^ (3 / 5 : ℝ) by positivity)]
  have near : ⌈L⌉₊ - L ≤ L ^ (-(3 / 7) : ℝ) := by
    rw [Real.rpow_neg pl.le, ← one_div, le_div_iff₀ (by positivity)]
    exact le_of_not_ge far
  have bound : L ^ (3 / 5 : ℝ) * (⌈L⌉₊ - L) ^ (2 / 5 : ℝ) ≤ L ^ (11 / 20 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pd near (by norm_num : (0 : ℝ) ≤ 2 / 5))
      (by positivity : 0 ≤ L ^ (3 / 5 : ℝ))).trans
    rw [← Real.rpow_mul pl.le, ← Real.rpow_add pl]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have cost := mul_le_mul_of_nonneg_left bound Sharp.coefficient_pos.le
  linarith only [cost, small, excess_nonneg le_top pl.le, mul_le_mul_of_nonneg_right
    (Sharp.coefficient_le.trans (by norm_num : (20 : ℝ) ≤ 10 ^ 13))
    (show 0 ≤ L ^ (11 / 20 : ℝ) by positivity)]

end SquarePacking.SquareCovering
