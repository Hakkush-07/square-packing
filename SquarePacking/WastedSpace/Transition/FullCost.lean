module

public import SquarePacking.WastedSpace.Transition.WrappedPrice
import Mathlib.Tactic.Linarith

/-! # Restricting the low-angle bill to windows with a wrapped entry -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans
open Charging Joint

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Spans.Family P (Joint.axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

open Classical in
/-- A retained window is full if its entering interval contains an
actual wrapped coordinate outside the exceptional set X. -/
def full (X : TransportDirection → Set ℝ) (i : Index f) : Bool :=
  match i with
  | ⟨j,.inl l⟩ => decide (∃ y ∈ labels W l, y ∈ Icc 0 L ∧
      y ∉ lowLines P (Joint.axis j) ∧ y ∉ X (Joint.axis j))
  | ⟨_,.inr _⟩ => false

theorem full_long (X : TransportDirection → Set ℝ) (i : Index f)
    (hi : full f X i = true) : long f i = true := by
  rcases i with ⟨j,i | i⟩
  · rfl
  · simp [full] at hi

theorem full_le_base (X : TransportDirection → Set ℝ) (R : Index f → Work)
    (μ : ℝ) (d : TransportDirection) :
    baseCost (windows f) R (full f X) W μ d ≤ baseCost (windows f) R (long f) W μ d := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : full f X i = true
  · simp only [low, hi, full_long f X i hi, le_refl]
  simp [low, hi]

theorem full_entry (X : TransportDirection → Set ℝ) (j : Bool) (i : ↥(f j).grid) :
    full f X ⟨j,.inl i⟩ = true ↔ ∃ y ∈ labels W i, y ∈ Icc 0 L ∧
      y ∉ lowLines P (Joint.axis j) ∧ y ∉ X (Joint.axis j) := by
  simp [full]

theorem capped_full (cut : TransportDirection → Set ℝ) (R : Index f → Work) (j : Bool)
    {μ a H X V : ℝ}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pw : 0 < W)
    (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ) (start : s ≤ -4) (stop : L + 5 ≤ r)
    (near : ∀ i, Adjusted (windows f i) (R i))
    (pa : 0 < a) (lt : a < μ) (ph : 0 < H) (nx : 0 ≤ X) (nz : 0 ≤ Z) (nv : 0 ≤ V)
    {E : Set ℝ} (size : volume E ≤ ENNReal.ofReal X)
    (excluded : lowLines P (Joint.axis j) ∪ cut (Joint.axis j) ⊆ E)
    (fin : baseCost (windows f) R (full f cut) W μ (Joint.axis j) ≠ ∞)
    (approx : straightError W (f j).large (fun i => R ⟨j, .inl i⟩)
      (magnitude P.pinwheelCompletion δ (Joint.axis j)) ≤ ENNReal.ofReal V)
    (room : X + Z + (((baseCost (windows f) R (full f cut) W μ (Joint.axis j)).toReal / 2 +
      2 * ξ * ((diskArea 200).toReal * P.waste)) / a + V / H) < L) :
    ∃ x ∈ Icc 0 L, x ∉ E ∧
      excess (magnitude P.pinwheelCompletion δ (Joint.axis j)) a L x ≤ ENNReal.ofReal H := by
  have grid := (f j).retained
  obtain ⟨Y,vol,hit⟩ := (f j).cover s ⟨le_rfl,by linarith⟩
  have cover (x) (hx : x ∈ Icc 0 L) (out : x ∉ E ∪ Y) :
      ∃ i : ↥(f j).grid, x ∈ Icc (edge W i) (edge W (i.val + 1)) := by
    obtain ⟨i,hi⟩ := hit x hx (fun h => out (.inr h))
    have t := grid.tube i
    rw [closedStrip,t.left,t.right,t.pos,TransverseFlow.initial,TransverseFlow.initial] at hi
    exact ⟨i,hi⟩
  have total : volume (E ∪ Y) ≤ ENNReal.ofReal (X + Z) := by
    rw [ENNReal.ofReal_add nx nz]
    exact (measure_union_le ..).trans (add_le_add size vol)
  have nw := P.waste_nonneg hl hl
  let c (i : ↥(f j).grid) := if full f cut ⟨j,.inl i⟩ then
    lowVariation ((f j).large i) (R ⟨j,.inl i⟩) μ else 0
  have sum : ∑ i, ENNReal.ofReal W * c i ≤
      baseCost (windows f) R (full f cut) W μ (Joint.axis j) := by
    apply grid_cost f j
    intro i
    simp only [c,low,mul_ite,mul_zero]
    rfl
  have nn (i : ↥(f j).grid) :
      0 ≤ (c i).toReal / 2 + ((f j).large i).floor / ((f j).large i).M :=
    add_nonneg (by positivity) (div_nonneg (grid.tube i).scaled.toBasic.floor
      (grid.tube i).scaled.toBasic.weight.pos.le)
  obtain ⟨i,x,board,out,inside,price,loss⟩ := good_label pw pa ph (add_nonneg nx nz)
    (by positivity) nv total cover nn (grid_caps f j hl pw sg nf sum fin) approx room
  have active := (full_entry f cut j i).mpr ⟨x,inside,board,
    fun h => out (.inl (excluded (.inl h))),fun h => out (.inl (excluded (.inr h)))⟩
  have finite := grid_finite pw sum fin i
  simp only [c,active,ite_true] at price finite
  have t := grid.tube i
  have cap := cap_profile hl hp hs t.scaled.toBasic t.slope finite
    (show cellCap ((f j).large i) (R ⟨j,.inl i⟩) μ < μ from price.trans_lt lt)
  let z : Index f := ⟨j,.inl i⟩
  have left : (R z).first ≤ ((f j).large i).l + 2 := (near z).1.2
  have right : ((f j).large i).r - 3 ≤ (R z).last := (near z).2.1
  rw [t.start] at left
  rw [t.stop] at right
  refine ⟨x,board,fun h => out (.inl h),?_⟩
  apply le_trans _ loss
  apply le_trans _ (lintegral_mono_set (show Icc (-2) (L + 2) ⊆ Icc (R z).first (R z).last from
    Icc_subset_Icc (by linarith) (by linarith)))
  apply lintegral_mono
  intro y
  exact ENNReal.ofReal_le_ofReal ((sub_le_sub_left ((cap y).trans price) _).trans
    (le_abs_self _))

end SquarePacking.WastedSpace.Transition
