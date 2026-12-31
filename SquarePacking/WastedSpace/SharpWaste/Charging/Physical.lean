module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Totals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of restarted pieces in physical coordinates

At time t, distribute variation uniformly per unit of transverse
length between the two live walls. The endpoint atoms are spread
over the two actual end sections. This positive measure counts
each piece separately, even if two opposite jumps cancel.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Tube

section
variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : Tube tile δ velField reading) (R : Work) (ν : Measure ℝ)

def withEnds :=
  ν.restrict (Ioc R.first R.last) +
    (ENNReal.ofReal |Q.value R R.first| • Measure.dirac R.first +
     ENNReal.ofReal |Q.value R R.last| • Measure.dirac R.last)

def strip := {p : Point | p.2 ∈ Ioo (Q.F.position p.1 Q.a) (Q.F.position p.1 Q.b)}

def physicalMass :=
  (((Q.withEnds R ν).prod volume).restrict Q.strip).map
    (fun p : Point => Q.d.physical p.swap)

end

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : Tube tile δ) (R : Work) (ν : Measure ℝ)

theorem physical_total :
    Q.physicalMass R ν univ = Q.interiorMass R ν + ∑ b, Q.jump R b := by
  have ms : MeasurableSet Q.strip :=
    (measurableSet_lt ((Q.F.continuous_trajectory Q.a).measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd
        ((Q.F.continuous_trajectory Q.b).measurable.comp measurable_fst))
  have sec (t : ℝ) : volume (Prod.mk t ⁻¹' Q.strip) = ENNReal.ofReal (Q.width t) :=
    Real.volume_Ioo (a := Q.F.position t Q.a) (b := Q.F.position t Q.b)
  rw [physicalMass,Measure.map_apply (f := fun p : Point => Q.d.physical p.swap)
    (Q.d.physical.continuous.measurable.comp measurable_swap)
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,Measure.prod_apply ms]
  simp_rw [sec]
  rw [withEnds,lintegral_add_measure,lintegral_add_measure,lintegral_smul_measure,
    lintegral_smul_measure,lintegral_dirac,lintegral_dirac,Fintype.sum_bool]
  simp only [interiorMass,smul_eq_mul,jump,Work.edge,↓reduceIte,Bool.false_eq_true,
    ENNReal.ofReal_mul (abs_nonneg _)]

theorem physical_line (x : ℝ) :
    Q.physicalMass R ν {p | (Q.d.physical.symm p).1 = x} = 0 := by
  have ms : MeasurableSet {p | (Q.d.physical.symm p).1 = x} :=
    measurableSet_eq_fun (measurable_fst.comp Q.d.physical.symm.continuous.measurable)
      measurable_const
  rw [physicalMass,Measure.map_apply (f := fun p : Point => Q.d.physical p.swap)
    (Q.d.physical.continuous.measurable.comp measurable_swap) ms]
  have eq : (fun p : Point => Q.d.physical p.swap) ⁻¹'
      {p | (Q.d.physical.symm p).1 = x} = (univ : Set ℝ) ×ˢ {x} := by
    ext p
    simp
  rw [eq]
  refine le_antisymm ((Measure.restrict_le_self _).trans ?_) bot_le
  rw [Measure.prod_prod,Real.volume_singleton,mul_zero]

end Tube

variable {α : Type*} [Fintype α] {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (ν : α → Measure ℝ)
    (d : TransportDirection)

open Classical in
def movingMeasure :=
  ∑ i, if (Q i).d = d then
    (if long i then 0 else (Q i).physicalMass (R i) (ν i)) else 0

theorem moving_measure :
    movingMeasure Q R long ν d univ = along Q d (moving Q R long ν) ∧
    ∀ x : ℝ, movingMeasure Q R long ν d {p | (d.physical.symm p).1 = x} = 0 := by
  classical
  constructor
  · rw [movingMeasure,sum_apply,along]
    apply Finset.sum_congr rfl
    intro i _
    unfold moving
    split_ifs <;> simp [Tube.physical_total]
  intro x
  rw [movingMeasure,sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (Q i).d = d
  · rw [ite_eq_left h,← h]
    cases long i <;> simp [Tube.physical_line]
  simp [h]

end SquarePacking.WastedSpace.SharpWaste.Charging
