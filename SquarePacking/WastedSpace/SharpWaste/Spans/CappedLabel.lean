module

public import SquarePacking.WastedSpace.SharpWaste.Spans.GoodLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A straight section controlled by the directional base cost

Price the retained cells at entry, then apply the two exclusions to
straight abscissas. The exceptional set can absorb further tests.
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

def excess (g : Point → ℝ) (a L x : ℝ) :=
  ∫⁻ t in Icc (-2) (L + 2), ENNReal.ofReal (g (x,t) - a)

theorem capped_label (R : Index f → Work) (j : Bool) {μ a H X V : ℝ}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pw : 0 < W)
    (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ) (start : s ≤ -4) (stop : L + 5 ≤ r)
    (near : ∀ i, Adjusted (windows f i) (R i))
    (pa : 0 < a) (lt : a < μ) (ph : 0 < H) (nx : 0 ≤ X) (nz : 0 ≤ Z) (nv : 0 ≤ V)
    {E : Set ℝ} (size : volume E ≤ ENNReal.ofReal X)
    (fin : baseCost (windows f) R (long f) W μ (axis j) ≠ ∞)
    (approx : straightError W (f j).large (fun i => R ⟨j, .inl i⟩)
      (magnitude P.pinwheelCompletion δ (axis j)) ≤ ENNReal.ofReal V)
    (room : X + Z + (((baseCost (windows f) R (long f) W μ (axis j)).toReal / 2 +
      2 * ξ * ((diskArea 200).toReal * P.waste)) / a + V / H) < L) :
    ∃ x ∈ Icc 0 L, x ∉ E ∧
      excess (magnitude P.pinwheelCompletion δ (axis j)) a L x ≤ ENNReal.ofReal H := by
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
  have nn (i : ↥(f j).grid) := cap_nonneg (grid.tube i).scaled.toBasic (R ⟨j,.inl i⟩) μ
  obtain ⟨i,x,board,out,_,price,loss⟩ := good_label pw pa ph (add_nonneg nx nz)
    (by positivity) nv total cover nn (cap_total f R j hl pw sg nf fin) approx room
  have t := grid.tube i
  have cap := cap_profile hl hp hs t.scaled.toBasic t.slope (low_finite f R j pw fin i)
    (price.trans_lt lt)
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

end SquarePacking.WastedSpace.SharpWaste.Spans
