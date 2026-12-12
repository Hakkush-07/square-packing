module

public import SquarePacking.CubePacking.CubicWaste.Boxes
public import SquarePacking.CubePacking.Asymptotics.PhaseBound
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Three halves for cubic wasted volume

The upper bound is a construction, valid for every real side at least one.
Only the matching lower direction in the final two statements needs the
boundary phase estimate. -/

@[expose] public section
noncomputable section

open Filter Asymptotics

namespace SquarePacking.HypercubePacking

namespace CubicWaste

private theorem scale {N : ℝ} (hN : 1 ≤ N) :
    ∃ j, (rad j) ^ 2 ≤ N ∧ Real.sqrt N ≤ 2 * rad j := by
  have hs : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near hs (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, ?_, ?_⟩
  · exact (pow_le_pow_left₀ (rad_pos j).le hlo 2).trans_eq (Real.sq_sqrt (by linarith))
  · unfold rad
    rw [pow_succ, mul_comm] at hhi
    exact hhi.le

/-- The count is uniform over all real side lengths in [N,2N]. -/
theorem comparable_boxes {N X Y Z : ℝ} (hN : 1 ≤ N)
    (hx : N ≤ X) (hy : N ≤ Y) (hz : N ≤ Z)
    (hx' : X ≤ 2 * N) (hy' : Y ≤ 2 * N) (hz' : Z ≤ 2 * N) :
    Fill (Box X Y Z) (X * Y * Z - 65536000000 * N ^ (3 / 2 : ℝ)) := by
  obtain ⟨j, hn, hs⟩ := scale hN
  have hp := rad_pos j
  have h0 : 0 < N := by linarith
  have hx0 := h0.le.trans hx
  have hy0 := h0.le.trans hy
  have hz0 := h0.le.trans hz
  have hv : X * Y * Z ≤ (2 * N) ^ 3 := by rw [pow_succ, pow_two]; gcongr
  have hh : N ^ (3 / 2 : ℝ) = Real.sqrt N ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h0.le]
    norm_num
  have hvol : X * Y * Z ≤ 8 * (Real.sqrt N) ^ 3 * (2 * rad j) ^ 3 := by
    apply hv.trans
    calc
      _ = 8 * (Real.sqrt N) ^ 3 * (Real.sqrt N) ^ 3 := by
        rw [show 8 * (Real.sqrt N) ^ 3 * (Real.sqrt N) ^ 3 = 8 * ((Real.sqrt N) ^ 2) ^ 3 by ring,
          Real.sq_sqrt h0.le]
        ring
      _ ≤ _ := by gcongr
  apply (arbitrary_box j X Y Z (hn.trans hx) (hn.trans hy) (hn.trans hz)).mono
  apply sub_le_sub le_rfl
  rw [hh]
  field_simp
  linarith only [hvol]

private theorem waste {L N : ℝ} (hn : 1 ≤ N) (hl : N ≤ L) (hu : L ≤ 2 * N) :
    minimumWaste 3 L ≤ 65536000000 * N ^ (3 / 2 : ℝ) := by
  have h := (comparable_boxes hn hl hl hl hu hu hu).count (by linarith)
  unfold minimumWaste
  linarith only [h]

end CubicWaste

/-- The construction keeps at least one edge of each tile parallel to a coordinate
axis. The coordinate direction need not be the same throughout the packing. -/
theorem exists_locallyAxial_packing_three_halves {L : ℝ} (hL : 1 ≤ L) :
    ∃ (n : ℕ) (P : Packing 3 (Fin n) L), P.LocallyAxial ∧
      L ^ 3 - n ≤ 65536000000 * L ^ (3 / 2 : ℝ) := by
  have hu : L ≤ 2 * L := by linarith
  obtain ⟨n, P, ha, h⟩ := (CubicWaste.comparable_boxes hL le_rfl le_rfl le_rfl hu hu hu).packing
  exact ⟨n, P, ha, by linarith only [h]⟩

/-- An explicit bound at every real side, independent of planar packing estimates. -/
theorem minimumWaste_three_upper {L : ℝ} (hL : 1 ≤ L) :
    minimumWaste 3 L ≤ 65536000000 * L ^ (3 / 2 : ℝ) :=
  CubicWaste.waste hL le_rfl (by linarith)

/-- Three halves is an unconditional upper exponent for cubic wasted volume. -/
theorem minimumWaste_three_isBigO_three_halves :
    minimumWaste 3 =O[atTop] (fun L : ℝ => L ^ (3 / 2 : ℝ)) := by
  apply IsBigO.of_bound 65536000000
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have h : 0 ≤ L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (minimumWaste_nonneg h), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg h _)]
  exact minimumWaste_three_upper hL

/-- The upper bound is uniform even if the fractional part depends on k. -/
theorem minimumWaste_three_fraction_upper {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    minimumWaste 3 (k + r) ≤ 65536000000 * (k : ℝ) ^ (3 / 2 : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact CubicWaste.waste hk' (by linarith) (by linarith)

/-- In particular this gives the upper exponent at half-integer sides. -/
theorem minimumWaste_three_halfInteger_upper :
    (fun k => minimumWaste 3 (halfSide k)) =O[atTop] (fun k => (k : ℝ) ^ (3 / 2 : ℝ)) := by
  apply IsBigO.of_bound 65536000000
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (minimumWaste_nonneg (halfSide_pos k).le),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact minimumWaste_three_fraction_upper hk (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- A lower estimate proportional to distance from the integers suffices for the
matching order at every fixed nonzero fractional part. -/
theorem minimumWaste_three_fixed_fraction_theta_of_lower
    {c : ℝ} (hc : 0 < c) (h : ∀ L : ℝ, 1 ≤ L →
      c * L ^ (3 / 2 : ℝ) * integerDistance L ≤ minimumWaste 3 L)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (fun k : ℕ => minimumWaste 3 (k + r)) =Θ[atTop] (fun k => (k : ℝ) ^ (3 / 2 : ℝ)) := by
  have hd : 0 < integerDistance r := by
    apply abs_pos.mpr
    intro hz
    have e := sub_eq_zero.mp hz
    have lo : (0 : ℝ) < (round r : ℤ) := e ▸ hr
    have hi : ((round r : ℤ) : ℝ) < 1 := e ▸ hr'
    have h₀ : (0:ℤ) < round r := by exact_mod_cast lo
    have h₁ : round r < (1:ℤ) := by exact_mod_cast hi
    omega
  constructor
  · apply IsBigO.of_bound 65536000000
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (minimumWaste_nonneg (by positivity : 0 ≤ (k : ℝ) + r)),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact minimumWaste_three_fraction_upper hk hr.le hr'.le
  · apply IsBigO.of_bound (1 / (c * integerDistance r))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl := h (k + r) (by linarith)
    have he : integerDistance ((k : ℝ) + r) = integerDistance r := by
      simp only [integerDistance, round_natCast_add, Int.cast_add, Int.cast_natCast]
      congr 1
      ring
    rw [he] at hl
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg k) (le_add_of_nonneg_right hr.le)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (minimumWaste_nonneg (by positivity : 0 ≤ (k : ℝ) + r))]
    field_simp
    linarith only [hl, mul_le_mul_of_nonneg_left hp (mul_pos hc hd).le]

/-- The fixed-fraction conclusion conditional on the boundary phase estimate. -/
theorem minimumWaste_three_fixed_fraction_theta_of_phase_balance
    {A τ₀ : ℝ} (hA : 0 < A) (ht : 0 < τ₀) (balance : CubicPhaseBalance A τ₀)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (fun k : ℕ => minimumWaste 3 (k + r)) =Θ[atTop] (fun k => (k : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := minimumWaste_three_of_phase_balance hA ht balance
  exact minimumWaste_three_fixed_fraction_theta_of_lower hc h hr hr'

theorem minimumWaste_three_halfInteger_theta_of_phase_balance
    {A τ₀ : ℝ} (hA : 0 < A) (ht : 0 < τ₀) (balance : CubicPhaseBalance A τ₀) :
    (fun k => minimumWaste 3 (halfSide k)) =Θ[atTop] (fun k => (k : ℝ) ^ (3 / 2 : ℝ)) :=
  minimumWaste_three_fixed_fraction_theta_of_phase_balance hA ht balance
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)

end SquarePacking.HypercubePacking
