module

public import SquarePacking.WastedSpace.BelowInteger.ScaleIdentity
public import SquarePacking.WastedSpace.Row.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The price of exceeding the grid count at any offset
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open FourAngles

/-- Any packing with more than the grid count must pay the full leading
cost to relative precision, even when that cost tends to zero after
division by k^(3/5). -/
theorem relative_extra_on {K : ℕ → ℕ} (growK : Tendsto K atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ᶠ i in atTop, r i ∈ Ico (0 : ℝ) 1)
    (apart : Tendsto (fun i => (1 - r i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {n : ℕ}, K i ^ 2 < n →
      ∀ P : Packing (Fin n) (K i + r i) (K i + r i),
      (1 - ε) * coefficientAt (r i) * (K i : ℝ) ^ (3 / 5 : ℝ) ≤ P.waste := by
  have ph : 0 < coefficientAt (1 / 2) := by
    rw [Row.coefficient_eq (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    unfold sideCoefficient
    positivity
  obtain ⟨Y,_,far⟩ := coefficient_le
    (by positivity : 0 < ε * coefficientAt (1 / 2) / 4)
  obtain ⟨X,hX⟩ := eventually_atTop.1 far
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp growK)
  have gap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).comp apart
  filter_upwards [hr,growK.eventually (Row.extra_lower (mul_pos pe ph)),
    grow.eventually (eventually_ge_atTop X),
    gap.eventually (eventually_ge_atTop Y),
    growK.eventually (eventually_gt_atTop 0)] with i hk old big high hp
  intro n more P
  have pk : 0 < (K i : ℝ) := by positivity
  let L : ℝ := K i + r i
  have kl : (K i : ℝ) ≤ L := le_add_of_nonneg_right hk.1
  have pl := pk.trans_le kl
  have pf : 0 < coefficientAt (r i) := by
    rw [Row.coefficient_eq hk.2.le]
    have := sub_pos.mpr hk.2
    unfold sideCoefficient
    positivity
  rcases le_or_gt (r i) (1 / 2) with small | large
  · have coeff : coefficientAt (1 / 2) ≤ coefficientAt (r i) := by
      rw [Row.coefficient_eq (by norm_num : (1 : ℝ) / 2 ≤ 1),Row.coefficient_eq hk.2.le]
      unfold sideCoefficient
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num)
        (by linarith) (by norm_num)) (by positivity)
    apply (le_div_iff₀ (by positivity)).mp
    linarith only [old _ ⟨hk.1,hk.2.le⟩ more P,mul_le_mul_of_nonneg_left coeff pe.le]
  let q := 2 * (1 - r i)
  have pq : 0 < q := by unfold q; linarith [hk.2]
  have sq : q ≤ 1 := by unfold q; linarith
  let x := rootScale (L / q)
  have lx : L ≤ L / q := (le_div_iff₀ pq).mpr (mul_le_of_le_one_right pl.le sq)
  have hx : X ≤ x := le_trans big (Real.rpow_le_rpow pk.le (kl.trans lx) (by norm_num))
  obtain ⟨side,law,scale⟩ := scale_identities pl pq (r := r i) rfl
  have enough : Y ≤ q * x ^ 9 := by
    rw [show q * x ^ 9 = _ from law]
    apply le_trans high
    exact Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hk.2.le) (by positivity))
      (mul_le_mul (by unfold q; linarith [hk.2]) (Real.rpow_le_rpow pk.le kl (by norm_num))
        (by positivity) pq.le) (by norm_num)
  have scaleBound : ∀ P' : Packing (Fin n) (q * x ^ 30) (q * x ^ 30),
      (1 - ε) * coefficientAt (1 / 2) * (q * x ^ 18) ≤ P'.waste := by
    intro P'
    have px : 0 < x := Real.rpow_pos_of_pos (div_pos pl pq) _
    apply (le_div_iff₀ (by positivity)).mp
    have b := hX x hx pq sq enough (a := r i) (l := K i) rfl side P'
    linarith only [b,mul_pos pe ph]
  change q * x ^ 30 = L at side
  change coefficientAt (1 / 2) * (q * x ^ 18) = _ at scale
  rw [mul_assoc (1 - ε),scale,side] at scaleBound
  by_cases ok : ε ≤ 1
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow pk.le kl (by norm_num)) pf.le) (sub_nonneg.mpr ok)).trans (scaleBound P)
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) pf.le) (by positivity)).trans
    (P.waste_nonneg pl.le pl.le)

theorem relative_extra {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Ico (0 : ℝ) 1)
    (apart : Tendsto (fun k => (1 - r k) * (k : ℝ) ^ (3 / 7 : ℝ)) atTop atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {n : ℕ}, k ^ 2 < n → ∀ P : Packing (Fin n) (k + r k) (k + r k),
      (1 - ε) * coefficientAt (r k) * (k : ℝ) ^ (3 / 5 : ℝ) ≤ P.waste :=
  relative_extra_on tendsto_id hr apart pe

end SquarePacking.WastedSpace.BelowInteger
