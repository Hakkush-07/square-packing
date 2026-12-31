module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Partner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measurability on the plane of starting points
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

theorem Pieces.measurable (p : Pieces S T U d K) :
    Measurable (Function.uncurry (field S T U)) := by
  let V (i : α) (z : Point) :=
    (strip (T i) z.1).indicator (fun _ => trace (T i) (U i) z.1) z.2
  change Measurable (fun z : Point => ∑ i ∈ S, V i z)
  apply Finset.measurable_fun_sum
  intro i hi
  have m : Measurable (trace (T i) (U i)) :=
    (p.data i hi).cont.measurable.indicator measurableSet_Icc
  have ms : MeasurableSet {z : Point | z.2 ∈ strip (T i) z.1} :=
    (measurableSet_lt (((T i).F.continuous_trajectory _).measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd
        (((T i).F.continuous_trajectory _).measurable.comp measurable_fst))
  exact (m.comp measurable_fst).indicator ms

theorem measurable_drop {G : TransverseFlow v u} {V : ℝ → ℝ → ℝ}
    (cv : ContDiff ℝ 1 v) (m : Measurable (Function.uncurry V)) (c : Cut χ) (a : Cut ψ)
    (h : ℝ) : Measurable (Function.uncurry (dropAt V G χ ψ h)) := by
  have ml : Measurable G.label :=
    (continuous_iff_continuousAt.mpr fun z => (G.hasFDerivAt_label cv z).continuousAt).measurable
  have mx : Measurable (fun z : Point => move G z.1 (z.1+h) z.2) :=
    G.continuous_position.measurable.comp
      ((measurable_fst.add_const h).prodMk (ml.comp measurable_swap))
  have mm := m.comp ((measurable_fst.add_const h).prodMk mx)
  exact (((measurable_const.mul (c.cont.measurable.comp measurable_snd)).mul
    (a.cont.measurable.comp measurable_fst)).mul
      ((m.sub mm).max measurable_const)).ennreal_ofReal

def bulk (f : ℝ → ℝ → ℝ≥0∞) := ∫⁻ t, ∫⁻ x, f t x

variable {f b : ℝ → ℝ → ℝ≥0∞}

theorem bulk_mono (le : ∀ t x, f t x ≤ b t x) : bulk f ≤ bulk b :=
  lintegral_mono fun t => lintegral_mono (le t)

theorem bulk_add (m : Measurable (Function.uncurry f)) (b : ℝ → ℝ → ℝ≥0∞) :
    bulk (fun t x => f t x + b t x) = bulk f + bulk b := by
  have k (t : ℝ) : Measurable (f t) := m.comp (measurable_const.prodMk measurable_id')
  unfold bulk
  simp_rw [lintegral_add_left (k _)]
  rw [lintegral_add_left m.lintegral_prod_right]

theorem bulk_mul (f : ℝ → ℝ → ℝ≥0∞) :
    bulk (fun t x => 2 * f t x) = 2 * bulk f := by
  unfold bulk
  simp_rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]

end SquarePacking.WastedSpace.SharpWaste.Spans
