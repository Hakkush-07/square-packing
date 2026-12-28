module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction to two finite direction tests

The tests need only be supplied for bounded-waste boards. This file
also converts from the normalizing scale on the actual board to the
integer part of its side.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Real FourAngles Filter Asymptotics

def DirectionTests (r : ℝ) (boards : ℕ → ℝ := fun k => k + r) :=
  ∀ s > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    let L := boards k
    let E := L ^ (3 / 5 : ℝ)
    ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste / E ≤ coefficientAt r →
      ∃ Bv Bh Tv Th Nv Nh : ℝ, 0 ≤ Bv ∧ 0 ≤ Bh ∧
        Test r s Bv Th Nv ∧ Test r s Bh Tv Nh ∧
        Bv + Bh + Tv + Th + Nv + Nh ≤ 2 * (P.waste / E) + s

variable {r : ℝ}

theorem upper_limit (hr : 0 ≤ r) (hu : r < 1) {u : ℝ} (lt : coefficientAt r < u) :
    ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      orientationWaste 4 L / L ^ (3 / 5 : ℝ) < u := by
  obtain ⟨C,hc,K,h⟩ := four_orientation_upper hr hu
  have large : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr) tendsto_natCast_atTop_atTop
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp large
  have up : Tendsto (fun k : ℕ =>
      coefficientAt r + C * ((k : ℝ) + r) ^ (-(1 / 20) : ℝ)) atTop (nhds (coefficientAt r)) := by
    simpa using (small.const_mul C).const_add (coefficientAt r)
  filter_upwards [eventually_ge_atTop K, large.eventually (eventually_gt_atTop 0),
    up.eventually (gt_mem_nhds lt)] with k hk pos b
  let L := (k : ℝ) + r
  have lp : 0 < L := pos
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (h k hk).2
    (rpow_pos_of_pos lp (3 / 5)).le)
  rw [add_div,mul_div_cancel_right₀ _ (rpow_pos_of_pos lp _).ne',mul_div_assoc,
    ← rpow_sub lp,show (11 / 20 : ℝ) - 3 / 5 = -(1 / 20) by norm_num]
  exact b

theorem DirectionTests.lower {boards : ℕ → ℝ} (test : DirectionTests r boards) (hu : r < 1)
    {u : ℝ} (lt : u < coefficientAt r) :
    ∀ᶠ k : ℕ in atTop,
      let L := boards k
      u < minimumWaste L / L ^ (3 / 5 : ℝ) := by
  let s := (coefficientAt r - u) / 4
  have ps : 0 < s := by unfold s; linarith
  filter_upwards [test s ps] with k tests
  let L := boards k
  obtain ⟨P⟩ := packingNumber_attained L L
  have eq : minimumWaste L = P.waste := by simp [minimumWaste,Packing.waste]
  change u < minimumWaste L / _
  rw [eq]
  by_contra! bad
  obtain ⟨_,_,_,_,_,_,v,h,col,row,total⟩ := tests P (bad.trans lt.le)
  have a := both_directions hu ps v h col row total
  unfold s at a
  linarith only [bad,a,lt]

theorem DirectionTests.limit (test : DirectionTests r) (hr : 0 < r) (hu : r < 1)
    (w : ℝ → ℝ) (lo : ∀ x > 0, minimumWaste x ≤ w x)
    (hi : ∀ x > 0, w x ≤ orientationWaste 4 x) :
    Tendsto (fun k : ℕ => w (k + r) / ((k : ℝ) + r) ^ (3 / 5 : ℝ)) atTop
      (nhds (coefficientAt r)) := by
  rw [tendsto_order]
  constructor
  · intro u lt
    filter_upwards [test.lower hu lt] with k b
    exact b.trans_le (div_le_div_of_nonneg_right (lo _ (by positivity)) (by positivity))
  intro u lt
  filter_upwards [upper_limit hr.le hu lt] with k b
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hi _ (by positivity)) (by positivity)) b

theorem integer_scale {w : ℝ → ℝ} (hr : 0 < r) (hu : r < 1)
    (h : Tendsto (fun k : ℕ => w (k + r) / ((k : ℝ) + r) ^ (3 / 5 : ℝ)) atTop
      (nhds (coefficientAt r))) :
    (fun k : ℕ => w (k + r)) ~[atTop] (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have pf : 0 < coefficientAt r := mul_pos (by norm_num) (optimizer_pos hu)
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have shift : Tendsto (fun k : ℕ => ((k : ℝ) + r) / (k : ℝ)) atTop (nhds 1) := by
    apply (show Tendsto (fun k : ℕ => 1 + r * (k : ℝ)⁻¹) atTop (nhds 1) by
      simpa using (inv.const_mul r).const_add 1).congr'
    filter_upwards [eventually_gt_atTop 0] with k pk
    have p : 0 < (k : ℝ) := by exact_mod_cast pk
    field_simp
  have factor := shift.rpow_const (p := (3 / 5 : ℝ)) (Or.inl one_ne_zero)
  have scale := (h.div_const (coefficientAt r)).mul factor
  rw [div_self pf.ne',one_rpow,one_mul] at scale
  apply isEquivalent_of_tendsto_one
  apply scale.congr'
  filter_upwards [eventually_gt_atTop 0] with k pk
  simp only [Pi.div_apply,div_rpow (by positivity : 0 ≤ (k : ℝ) + r) (Nat.cast_nonneg k)]
  have p : 0 < (k : ℝ) := by exact_mod_cast pk
  field_simp

theorem DirectionTests.asymptotic (test : DirectionTests r) (hr : 0 < r) (hu : r < 1) :
    (fun k : ℕ => minimumWaste (k + r)) ~[atTop]
        (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) ∧
    (fun k : ℕ => orientationWaste 4 (k + r)) ~[atTop]
        (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have le (x : ℝ) (p : 0 < x) := minimumWaste_le_orientationWaste 4 p.le
  exact ⟨integer_scale hr hu (test.limit hr hu _ (fun _ _ => le_rfl) le),
    integer_scale hr hu (test.limit hr hu _ le (fun _ _ => le_rfl))⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
