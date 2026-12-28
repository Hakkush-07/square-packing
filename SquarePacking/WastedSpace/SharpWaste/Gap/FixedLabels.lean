module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CrossFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transporting the discarded labels from one fixed section
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {v w : Point → ℝ} {s r L B E D : ℝ} {ι : Type} {tile : ι → UnitSquare}
    {δ : ℝ} {d : TransportDirection} {F : TransverseFlow v s} {G : TransverseFlow w s}
    {cost : ℝ → ℝ}

/-- The crossing labels are fixed before choosing any leaf of F.
The time interval in the conclusion is physical, and can be restricted
further on any given leaf. -/
def FixedLabels (F : TransverseFlow v s) (G : TransverseFlow w s) (L B : ℝ)
    (A : Set ℝ) :=
  MeasurableSet A ∧ volume A ≤ ENNReal.ofReal B ∧ ∀ b,
    volume {t ∈ Icc 0 L | F.position t b ∈ Icc 0 L ∧ crossingLabel F G b t ∈ A} ≤
      ENNReal.ofReal B

theorem fixed_labels (budget : EntryBudget tile δ d G r cost)
    (hw : ContDiff ℝ 1 w) (perp : ∀ p, w p.swap = -v p)
    (hl : 0 ≤ L) (sub : Icc 0 L ⊆ Icc s r)
    (mass : (∫ z, cost z) ≤ E) (travel : ∀ t b, |G.position t b - b| ≤ D)
    {U : Set ℝ} (mu : MeasurableSet U) (bound : volume U ≤ ENNReal.ofReal B) (nb : 0 ≤ B) :
    ∃ A : Set ℝ, FixedLabels F G L (B + 4 * D + 2 * E) A ∧
    ∀ z ∈ Icc 0 L ×ˢ Icc 0 L, G.label z ∉ A →
      ∃ a ∈ Icc 0 L, a ∉ U ∧ z.1 = move G 0 z.2 a := by
  have nd : 0 ≤ D := (abs_nonneg _).trans (travel 0 0)
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans mass
  let V := U ∪ (Icc (-(2 * D)) 0 ∪ Icc L (L + 2 * D))
  have mv : MeasurableSet V := mu.union (measurableSet_Icc.union measurableSet_Icc)
  have cv : volume V ≤ ENNReal.ofReal (B + 4 * D) := by
    refine (measure_union_le ..).trans ((add_le_add bound (measure_union_le ..)).trans ?_)
    rw [volume_Icc,volume_Icc,zero_sub,neg_neg,add_sub_cancel_left,
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add nb (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let A := G.position 0 ⁻¹' V
  have ma : MeasurableSet A :=
    (G.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable mv
  have ca : volume A ≤ ENNReal.ofReal (B + 4 * D + E) := by
    refine (entering_width budget hw (sub (left_mem_Icc.mpr hl)) mv).trans
      ((add_le_add cv (ENNReal.ofReal_le_ofReal mass)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) ne]
  refine ⟨A,⟨ma,ca.trans (ENNReal.ofReal_le_ofReal (by linarith)),?_⟩,?_⟩
  · intro b
    have c : Continuous (crossingLabel F G b) :=
      continuous_iff_continuousAt.mpr fun t => (crossing_derivative F G hw perp b t).continuousAt
    have m := (measurableSet_Icc (a := (0 : ℝ)) (b := L)).inter
      (((F.continuous_trajectory b).measurable (measurableSet_Icc (a := (0 : ℝ)) (b := L))).inter
        (c.measurable ma))
    refine (crossing_width budget hw perp m (fun _ h => sub h.2.1) (fun _ h => h.2.2)).trans
      ((add_le_add ca (ENNReal.ofReal_le_ofReal mass)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro z hz out
  let a := G.position 0 (G.label z)
  have free : a ∉ V := out
  have edge : |a - z.1| ≤ 2 * D := by
    have h := travel z.2 (G.label z)
    rw [G.position_label] at h
    exact (abs_sub_le a (G.label z) z.1).trans
      (by rw [abs_sub_comm (G.label z) z.1]; linarith [travel 0 (G.label z)])
  have left : 0 ≤ a := le_of_not_ge fun h => free
    (.inr (.inl ⟨by linarith [hz.1.1,abs_le.mp edge],h⟩))
  have right : a ≤ L := le_of_not_ge fun h => free
    (.inr (.inr ⟨h,by linarith [hz.1.2,abs_le.mp edge]⟩))
  refine ⟨a,⟨left,right⟩,fun h => free (.inl h),?_⟩
  rw [move,show G.label (a,0) = G.label z from G.label_position ..,G.position_label]

end SquarePacking.WastedSpace.SharpWaste.Gap
