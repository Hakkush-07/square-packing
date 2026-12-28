module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Continuous
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The variation measure along a material piece

Extend by the two endpoint values. This keeps the two jumps to
zero out of the interior measure, so they can be paid separately.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {l r : ℝ} {f : ℝ → ℝ}

def stopTime (l r t : ℝ) := max l (min r t)

theorem stopTime_eq {t : ℝ} (ht : t ∈ Icc l r) : stopTime l r t = t := by
  rw [stopTime,min_eq_right ht.2,max_eq_right ht.1]

theorem stop_variation (lr : l ≤ r) (f : ℝ → ℝ) :
    eVariationOn (f ∘ stopTime l r) univ ≤ eVariationOn f (Icc l r) :=
  eVariationOn.comp_le_of_monotoneOn f _ (fun _ _ _ _ h =>
    max_le_max le_rfl (min_le_min le_rfl h)) fun _ _ =>
      ⟨le_max_left ..,max_le lr (min_le_left ..)⟩

def TimeMeasure (f : ℝ → ℝ) (l r : ℝ) (ν : Measure ℝ) :=
  ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ r → ν (Ioc a b) = eVariationOn f (Icc a b)

theorem time_measure (lr : l ≤ r) (c : Continuous f) (h : BoundedVariationOn f (Icc l r)) :
    ∃ ν, TimeMeasure f l r ν := by
  let g := f ∘ stopTime l r
  have cg : Continuous g := c.comp (continuous_const.max (continuous_const.min continuous_id))
  have bv : BoundedVariationOn g univ := ne_top_of_le_ne_top h (stop_variation lr f)
  let F : StieltjesFunction ℝ := {
    toFun := variationOnFromTo g univ l
    mono' := monotoneOn_univ.mp
      (variationOnFromTo.monotoneOn bv.locallyBoundedVariationOn (mem_univ _))
    right_continuous' := fun _ =>
      bv.continuousWithinAt_variationOnFromTo_Ici cg.continuousWithinAt }
  refine ⟨F.measure,?_⟩
  intro a b la ab br
  rw [F.measure_Ioc]
  change ENNReal.ofReal (variationOnFromTo g univ l b - variationOnFromTo g univ l a) = _
  rw [variationOnFromTo.sub_right bv.locallyBoundedVariationOn (mem_univ _) (mem_univ _)
    (mem_univ _),variationOnFromTo.eq_of_le _ _ ab,univ_inter,
    ENNReal.ofReal_toReal (bv.mono (subset_univ _))]
  exact eVariationOn.congr fun t ht =>
    congrArg f (stopTime_eq ⟨la.trans ht.1,ht.2.trans br⟩)

namespace Tube

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B H : ℝ}
    {Q : Tube tile δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

theorem Ready.time_measure (r : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (fin : Q.total R ≠ ∞) :
    ∃ ν, TimeMeasure (Q.value R) R.first R.last ν := by
  apply Charging.time_measure r.timeOrder (r.continuous hd hp)
  intro eq
  exact fin (by rw [total,variation,eq,ENNReal.mul_top (ENNReal.ofReal_pos.mpr r.weight.pos).ne'])

def interiorMass (Q : Tube tile δ) (R : Work) (ν : Measure ℝ) :=
  ∫⁻ t in Ioc R.first R.last, ENNReal.ofReal (Q.width t) ∂ν

theorem interior_bound {ν : Measure ℝ} (lr : R.first ≤ R.last)
    (law : TimeMeasure (Q.value R) R.first R.last ν) {D : ℝ}
    (bound : ∀ t ∈ Icc R.first R.last, Q.width t ≤ D) :
    Q.interiorMass R ν ≤ variation D (Q.value R) R.first R.last := by
  have le : Q.interiorMass R ν ≤ ∫⁻ _t in Ioc R.first R.last, ENNReal.ofReal D ∂ν := by
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    exact ENNReal.ofReal_le_ofReal (bound t ⟨ht.1.le,ht.2⟩)
  rwa [setLIntegral_const,law _ _ le_rfl lr le_rfl] at le

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
