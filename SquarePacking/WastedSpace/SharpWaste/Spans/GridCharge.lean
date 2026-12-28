module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ProfileScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing a charge over retained grid cells

Both the low cap and the high peak pay one half of the appropriate
variation and a floor proportional to the swept hole budget.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

theorem grid_cost (j : Bool) {A : Index f → ℝ≥0∞} {c : ↥(f j).grid → ℝ≥0∞}
    (eq : ∀ i, c i = A ⟨j, .inl i⟩) :
    ∑ i, c i ≤ along (windows f) (axis j) A := by
  classical
  let g := fun i : ↥(f j).grid => (⟨j,.inl i⟩ : Index f)
  have inj : Function.Injective g := by
    intro i k eq
    exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj eq).2)
  unfold along
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image g)) (by intros; exact zero_le))
  rw [Finset.sum_image inj.injOn]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (windows f (g i)).d = axis j := ((f j).retained.tube i).axis
  rw [ite_eq_left hi]
  exact (eq i).le

theorem grid_finite {ι : Type} [Fintype ι] {A : ℝ≥0∞} {c : ι → ℝ≥0∞}
    (pw : 0 < W) (le : ∑ i, ENNReal.ofReal W * c i ≤ A) (fin : A ≠ ∞) (i : ι) :
    c i ≠ ∞ := by
  have h := ne_top_of_le_ne_top fin ((Finset.single_le_sum (f := fun k => ENNReal.ofReal W * c k)
    (by intros; exact zero_le) (Finset.mem_univ i)).trans le)
  intro eq
  rw [eq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr pw).ne'] at h
  exact h rfl

theorem grid_caps (j : Bool) {B : ℝ≥0∞} {c : ↥(f j).grid → ℝ≥0∞}
    (hl : 0 ≤ L) (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (le : ∑ i, ENNReal.ofReal W * c i ≤ B) (fin : B ≠ ∞) :
    (∑ i, W * ((c i).toReal / 2 + ((f j).large i).floor / ((f j).large i).M)) ≤
      B.toReal / 2 + 2 * ξ * ((diskArea 200).toReal * P.waste) := by
  have grid := (f j).retained
  have low := ENNReal.toReal_mono fin le
  rw [ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (grid_finite pw le fin i))] at low
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal pw.le] at low
  have cost := sum_budgets (S := Finset.univ) hl grid.parallel (fun i _ => (grid.tube i).axis)
    (fun i _ => (grid.tube i).scaled.toBasic)
  apply le_trans _ (add_le_add (div_le_div_of_nonneg_right low (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 2 * ξ)))
  rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have t := grid.tube i
  have m := t.mass
  rw [cell_width] at m
  have b := t.scaled
  have pm := b.weight.pos
  have w : W ≤ 2 * ((f j).large i).M := by nlinarith
  rw [mul_add,← mul_div_assoc,b.floorSize]
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_iff₀ pm]
  linarith only [mul_le_mul_of_nonneg_right w (mul_nonneg nf b.budget_nn)]

end SquarePacking.WastedSpace.SharpWaste.Spans
