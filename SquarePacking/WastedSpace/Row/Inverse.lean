module

public import SquarePacking.WastedSpace.Row.Area
public import SquarePacking.WastedSpace.Row.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform inversion at the optimal side -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles

private theorem small_errors {C ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 2 * sideCoefficient * (C / (k : ℝ) ^ (2 / 5 : ℝ)) ^ (2 / 5 : ℝ) +
      2 * C / k ≤ ε := by
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ))
  have tiny := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp grow
  have a := (tendsto_const_nhds (x := C)).div_atTop tiny
  have b := (tendsto_const_nhds (x := 2 * C)).div_atTop grow
  have h := ((a.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 5))).const_mul
    (2 * sideCoefficient)).add b
  rw [zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0),mul_zero,add_zero] at h
  exact h.eventually_le_const pe

/-- Factor the area excess at an attained side. The factor 2(k+1)
suffices uniformly, all the way to the upper grid. -/
private theorem area_cost {n k : ℕ} (hk : 1 ≤ k) (h : n ∈ Ioc (k ^ 2) ((k + 1) ^ 2))
    (P : Packing (Fin n) (minimumSide n) (minimumSide n)) {C : ℝ}
    (bound : (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n) ≤ C) :
    P.waste / (k : ℝ) ^ (3 / 5 : ℝ) ≤
      2 * ((k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n)) + 2 * C / k := by
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨_,lo,hi⟩ := roots h
  have cost : P.waste ≤ (minimumSide n - √n) * (2 * (k + 1 : ℝ)) := by
    rw [Packing.waste,Fintype.card_fin]
    linarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (show minimumSide n + √n ≤ 2 * (k + 1 : ℝ) by
        linarith only [lo,hi]) (area_nonneg n)]
  have eq : (k : ℝ) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (3 / 5 : ℝ) = k := by
    rw [← rpow_add pk,show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num,rpow_one]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) ^ (2 / 5 : ℝ))
  rw [mul_left_comm _ (_ + _) _,eq,add_mul,div_mul_cancel₀ _ pk.ne']
  linarith only [bound,mul_le_mul_of_nonneg_left cost
    (by positivity : 0 ≤ (k : ℝ) ^ (2 / 5 : ℝ))]

/-- The waste bound for *all* packings with an extra tile avoids
inverting a discontinuous capacity function. Replacing the shortfall
of the actual side by that of the area side costs a vanishing error. -/
theorem inverse_lower {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ioc (k ^ 2) ((k + 1) ^ 2),
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ) ≤
        (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n) + ε := by
  let C := sideCoefficient + 610000
  have pc : 0 < sideCoefficient := by unfold sideCoefficient; positivity
  filter_upwards [eventually_ge_atTop 1,extra_lower pe,small_errors (C := C) pe]
    with k hk lower errors
  intro n hn
  obtain ⟨a,b,c⟩ := roots hn
  let r := minimumSide n - k
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (a.le.trans b),by unfold r; linarith⟩
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have pn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.zero_le _ |>.trans_lt hn.1)
  have bound : (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n) ≤ C := by
    apply (mul_le_mul_of_nonneg_right (row_scale hn.1.le) (area_nonneg n)).trans
    apply ((count_compare n).trans (count_upper ((Nat.zero_le _).trans_lt hn.1))).trans
    exact add_le_add (mul_le_of_le_one_right pc.le
      (rpow_le_one (gap_bounds n).1 (gap_bounds n).2.le (by norm_num)))
      (mul_le_of_le_one_right (by norm_num) (rpow_le_one_of_one_le_of_nonpos pn (by norm_num)))
  have shift : minimumSide n - √n ≤ C / (k : ℝ) ^ (2 / 5 : ℝ) :=
    (le_div_iff₀' (by positivity)).mpr bound
  have gap : gridGap n ^ (2 / 5 : ℝ) ≤ (1 - r) ^ (2 / 5 : ℝ) +
      (C / (k : ℝ) ^ (2 / 5 : ℝ)) ^ (2 / 5 : ℝ) := by
    rw [row_gap hn, show (k : ℝ) + 1 - √n = (1 - r) + (minimumSide n - √n) by unfold r; ring]
    exact (rpow_add_le_add_rpow (sub_nonneg.mpr hr.2) (area_nonneg n)
      (by norm_num) (by norm_num)).trans (add_le_add le_rfl
        (rpow_le_rpow (area_nonneg n) shift (by norm_num)))
  obtain ⟨_,⟨P⟩⟩ := minimumSide_attained n
  have pay := lower r hr hn.1
  rw [show (k : ℝ) + r = minimumSide n by unfold r; ring,coefficient_eq hr.2] at pay
  linarith only [pay P,area_cost hk hn P bound,errors,mul_le_mul_of_nonneg_left gap pc.le]

theorem count_bounds {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ioc (k ^ 2) ((k + 1) ^ 2),
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ) ≤
        (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n) + ε ∧
      (n : ℝ) ^ (1 / 5 : ℝ) * (CompressionAngles.side 4 n - √n) ≤
        sideCoefficient * gridGap n ^ (2 / 5 : ℝ) + ε := by
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := tiny.const_mul 610000
  rw [mul_zero] at lim
  obtain ⟨N,bound⟩ := eventually_atTop.1 (lim.eventually_le_const pe)
  filter_upwards [inverse_lower pe,eventually_ge_atTop N] with k low hk
  intro n hn
  have big := (hk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) k)).trans hn.1.le
  exact ⟨low n hn,(count_upper ((Nat.zero_le _).trans_lt hn.1)).trans
    (add_le_add le_rfl (bound n big))⟩

/-- Normalize by the row index, so consecutive counts share a scale. -/
theorem row_side {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ioc (k ^ 2) ((k + 1) ^ 2),
      |(k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n) -
        sideCoefficient * gridGap n ^ (2 / 5 : ℝ)| ≤ ε := by
  filter_upwards [count_bounds pe] with k bounds
  intro n hn
  obtain ⟨lo,hi⟩ := bounds n hn
  have step := (mul_le_mul_of_nonneg_right (row_scale hn.1.le) (area_nonneg n)).trans
    ((count_compare n).trans hi)
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [step]⟩

/-- Normalize by the count itself to obtain one formula for all n. -/
theorem side_limits :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ) * (minimumSide n - √n) -
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ) * (CompressionAngles.side 4 n - √n) -
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ)) atTop (𝓝 0) := by
  suffices both : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ (1 / 5 : ℝ) * (minimumSide n - √n) -
        sideCoefficient * gridGap n ^ (2 / 5 : ℝ)| < ε ∧
      |(n : ℝ) ^ (1 / 5 : ℝ) * (CompressionAngles.side 4 n - √n) -
        sideCoefficient * gridGap n ^ (2 / 5 : ℝ)| < ε by
    constructor <;> apply Metric.tendsto_nhds.mpr <;> intro ε he <;>
      simp only [Real.dist_eq,sub_zero]
    · exact (both ε he).mono fun _ h => h.1
    exact (both ε he).mono fun _ h => h.2
  intro ε he
  apply every_count
  filter_upwards [count_bounds (half_pos he)] with k bound
  intro n hn
  obtain ⟨lo,hi⟩ := bound n hn
  have cmp := mul_le_mul_of_nonneg_right (row_scale hn.1.le) (area_nonneg n)
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith only [he,lo,hi,cmp,count_compare n]

end SquarePacking.WastedSpace.Row
