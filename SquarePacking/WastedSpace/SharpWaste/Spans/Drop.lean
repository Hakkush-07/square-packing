module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrate a positive drop over the physical starting points

The transverse gate is evaluated at the starting point throughout.
This calculation only requires subadditivity of the positive part.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ velField reading} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}
variable {u : ℝ} {F : TransverseFlow (d.sectionVelocity velField) u}

def dropAt (V : ℝ → ℝ → ℝ) {v : Point → ℝ} {u : ℝ} (G : TransverseFlow v u)
    (χ ψ : ℝ → ℝ) (h t x : ℝ) :=
  ENNReal.ofReal (2 * χ x * ψ t * max (V t x - V (t+h) (move G t (t+h) x)) 0)

def tested (V : ℝ → ℝ → ℝ) {v : Point → ℝ} {u : ℝ} (G : TransverseFlow v u)
    (χ ψ : ℝ → ℝ) (h : ℝ) := ∫⁻ t, ∫⁻ x, dropAt V G χ ψ h t x

theorem Pieces.drop (p : Pieces S T U d K)
    (cv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (c : Cut χ) (a : Mask ψ g) (h t : ℝ) :
    (∫⁻ x, dropAt (field S T U) F χ ψ h t x) ≤
      ∑ i ∈ S, ENNReal.ofReal (2 * testWeight (T i) χ ψ t *
        max (trace (T i) (U i) t - trace (T i) (U i) (t+h)) 0) := by
  let M := fun i => max (trace (T i) (U i) t - trace (T i) (U i) (t+h)) 0
  let D := fun i x => (strip (T i) t).indicator (fun _ => M i) x
  have mp (i) : 0 ≤ M i := le_max_right ..
  have dp (i x) : 0 ≤ D i x := indicator_nonneg (fun _ _ => mp i) _
  have np := (a.range t).1
  let H := fun i x => 2 * χ x * ψ t * D i x
  have mh (i) : Measurable (H i) :=
    ((measurable_const.mul c.cont.measurable).mul measurable_const).mul
      (measurable_const.indicator measurableSet_Ioo)
  refine le_trans (b := ∫⁻ x, ∑ i ∈ S, ENNReal.ofReal (H i x)) ?_ ?_
  · apply lintegral_mono
    intro x
    dsimp only
    have nn := (c.range x).1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ H i x from
      mul_nonneg (by positivity) (dp i x)),dropAt,p.moved cv]
    apply ENNReal.ofReal_le_ofReal
    unfold H
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine max_le ?_ (Finset.sum_nonneg (fun i _ => dp i x))
    rw [field,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases e : x ∈ strip (T i) t
    · simp only [D,indicator_of_mem e,M,le_max_iff,le_refl,true_or]
    simp [D,e]
  rw [lintegral_finsetSum S (fun i _ => (mh i).ennreal_ofReal)]
  apply Finset.sum_le_sum
  intro i _
  let B := 2 * ψ t * M i
  have eq : (fun x => ENNReal.ofReal (H i x)) =
      (strip (T i) t).indicator (fun x => ENNReal.ofReal (χ x * B)) := by
    ext x
    by_cases e : x ∈ strip (T i) t
    · simp only [H,D,indicator_of_mem e,B]
      congr 1
      ring
    simp [H,D,e]
  rw [eq,strip,lintegral_indicator measurableSet_Ioo,← ofReal_integral_eq_lintegral_ofReal
    ((c.cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const B)
    (ae_of_all _ (fun x => mul_nonneg (c.range x).1
      (mul_nonneg (by positivity) (mp i)))),integral_mul_const, testWeight,aperture,
    integral_Icc_eq_integral_Ioo]
  apply le_of_eq
  congr 1
  unfold B M
  ring

theorem Pieces.tested_le (p : Pieces S T U d K)
    (cv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (c : Cut χ) (a : Mask ψ g) (h : ℝ) :
    tested (field S T U) F χ ψ h ≤ gainSum S T U χ ψ h := by
  apply (lintegral_mono (p.drop (F := F) cv c a h)).trans
  unfold gainSum gain
  apply le_of_eq
  apply lintegral_finsetSum
  intro i hi
  have b := p.data i hi
  have m : Measurable (trace (T i) (U i)) := b.cont.measurable.indicator measurableSet_Icc
  exact ((measurable_const.mul ((c.continuous b.order).mul a.cont).measurable).mul
    ((m.sub (m.comp (measurable_id'.add measurable_const))).max measurable_const)).ennreal_ofReal

end SquarePacking.WastedSpace.SharpWaste.Spans
