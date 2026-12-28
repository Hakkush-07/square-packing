module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the low charge and the floor on the retained grid
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter Spans.Joint

variable {n : ℕ} {x s r δ m α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) (x ^ 30) (x ^ 30)}
    (f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool)

/-- Identify the price on every retained cell, including the exceptional
labels. The factor two on the floor keeps it under separate control. -/
def Pays {ι α : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (μ : ℝ)
    (d : TransportDirection) (x : ℝ) (c : ℝ → ℝ) :=
  ∀ i, long i = true → (Q i).d = d → ∀ y ∈ Ioo (Q i).a (Q i).b,
    c y = ((lowVariation (Q i) (R i) μ).toReal / 2 + 2 * ((Q i).floor / (Q i).M)) * x ^ 12

def density := cellValue (x ^ 2) fun i : ↥(f j).grid => fun _ =>
  (cellCap ((f j).large i) (R ⟨j,.inl i⟩) (1 / x ^ 7) +
    ((f j).large i).floor / ((f j).large i).M) * x ^ 12

theorem density_pays (px : 0 < x) :
    Pays (windows f) R (long f) (1 / x ^ 7) (axis j) x (density f R j) := by
  rintro ⟨k,i⟩ keep dir y hy
  have eq : axis k = axis j := ((f k).axis i).symm.trans dir
  obtain rfl := axis_injective eq
  rcases i with i|i
  · have t := (f k).retained.tube i
    change y ∈ Ioo ((f k).large i).a ((f k).large i).b at hy
    rw [t.left,t.right] at hy
    unfold density
    rw [cell_eval (by positivity) _ (i := i) hy]
    change (cellCap _ _ _ + _) * _ =
      ((lowVariation ((f k).large i) (R ⟨k,.inl i⟩) _).toReal / 2 +
        2 * (((f k).large i).floor / ((f k).large i).M)) * _
    unfold cellCap
    ring
  cases keep

theorem density_nonneg (y : ℝ) : 0 ≤ density f R j y := by
  apply cell_nonneg
  intro i _
  have b := ((f j).retained.tube i).scaled.toBasic
  exact mul_nonneg (add_nonneg (cap_nonneg b _ _) (div_nonneg b.floor b.weight.pos.le))
    (by positivity)

theorem density_total {M ε : ℝ} (px : 0 < x) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (waste : P.waste ≤ M * x ^ 18)
    (fee : 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8)
    (fin : baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) (axis j) ≠ ∞) :
    let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) (axis j))
    (∫⁻ y, ENNReal.ofReal (density f R j y)) ≤ ENNReal.ofReal ((b / 2 + ε / 4) * x ^ 30) := by
  intro b
  have pw : 0 < x ^ 2 := by positivity
  have hl : 0 ≤ x ^ 30 := by positivity
  have budget := cap_total f R j hl pw sg nf fin
  have floors := grid_caps f j (B := 0) (c := fun _ => 0) hl pw sg nf (by simp) (by simp)
  simp only [ENNReal.toReal_zero,zero_div,zero_add] at floors
  have pay : 2 * ξ * ((diskArea 200).toReal * P.waste) ≤ ε / 8 * x ^ 18 := by
    have nd : 0 ≤ (diskArea 200).toReal := ENNReal.toReal_nonneg
    linarith only [mul_le_mul_of_nonneg_right fee (show 0 ≤ x ^ 18 by positivity),
      mul_le_mul_of_nonneg_left waste (show 0 ≤ 2 * ξ * (diskArea 200).toReal by positivity)]
  unfold density
  rw [cell_constant pw]
  · apply ENNReal.ofReal_le_ofReal
    simp_rw [← mul_assoc, mul_add]
    rw [← Finset.sum_mul,Finset.sum_add_distrib]
    have t := add_le_add budget floors
    apply (mul_le_mul_of_nonneg_right t (show 0 ≤ x ^ 12 by positivity)).trans
    unfold b normalized
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (by positivity)]
    rw [show ∀ t : ℝ, t * x ^ 30 = t * x ^ 18 * x ^ 12 by intro; ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [add_mul,div_right_comm _ _ (2 : ℝ),div_mul_cancel₀ _ (by positivity)]
    linarith only [pay]
  intro i
  have b := ((f j).retained.tube i).scaled.toBasic
  exact mul_nonneg (add_nonneg (cap_nonneg b _ _) (div_nonneg b.floor b.weight.pos.le))
    (by positivity)

theorem covered (beginning : s ≤ -4) (stop : x ^ 30 + 5 ≤ r) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (Z * x ^ 23) ∧
      ∀ y ∈ Icc 0 (x ^ 30), y ∉ E → ∃ i : ↥(f j).grid, y ∈ labels (x ^ 2) i := by
  obtain ⟨Y,vol,hit⟩ := (f j).cover s ⟨le_rfl,by linarith [show 0 ≤ x ^ 30 by positivity]⟩
  let S := range (edge (x ^ 2))
  have null : volume S = 0 := (countable_range _).measure_zero _
  refine ⟨Y ∪ S,(measure_union_le ..).trans (by rwa [null,add_zero]),?_⟩
  intro y hy out
  obtain ⟨i,hi⟩ := hit y hy (fun h => out (.inl h))
  have t := (f j).retained.tube i
  rw [closedStrip,t.left,t.right,t.pos,TransverseFlow.initial,TransverseFlow.initial] at hi
  exact ⟨i,lt_of_le_of_ne hi.1 (fun e => out (.inr ⟨_,e⟩)),
    lt_of_le_of_ne hi.2 (fun e => out (.inr ⟨_,e.symm⟩))⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
