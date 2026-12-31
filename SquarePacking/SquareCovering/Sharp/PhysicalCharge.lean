module

public import SquarePacking.SquareCovering.Sharp.GridVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation in physical width with both restart atoms -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection}

/-- At the two ends the comparison is charged on its actual live width. -/
theorem physical_charge (Q : CoverTube t L δ) (R : Work) (ν : Measure ℝ)
    (lr : R.first ≤ R.last) (law : TimeMeasure (Q.value R) R.first R.last ν)
    {D : ℝ} (nd : 0 ≤ D) (cap : ∀ u ∈ Icc R.first R.last, Q.width u ≤ D * Q.M) :
    Q.physicalMass R ν univ ≤ ENNReal.ofReal D * Q.total R +
      ∑ side, ENNReal.ofReal (|Q.value R (R.edge side)| * Q.width (R.edge side)) := by
  have ms : MeasurableSet Q.strip :=
    (measurableSet_lt ((Q.F.continuous_trajectory Q.a).measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd
        ((Q.F.continuous_trajectory Q.b).measurable.comp measurable_fst))
  have sec (t : ℝ) : volume (Prod.mk t ⁻¹' Q.strip) = ENNReal.ofReal (Q.width t) :=
    Real.volume_Ioo (a := Q.F.position t Q.a) (b := Q.F.position t Q.b)
  rw [Tube.physicalMass,Measure.map_apply (f := fun p : Point => Q.d.physical p.swap)
    (Q.d.physical.continuous.measurable.comp measurable_swap)
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,Measure.prod_apply ms]
  simp_rw [sec]
  rw [Tube.withEnds,lintegral_add_measure,lintegral_add_measure,lintegral_smul_measure,
    lintegral_smul_measure,lintegral_dirac,lintegral_dirac,Fintype.sum_bool]
  simp only [smul_eq_mul,Work.edge,↓reduceIte,Bool.false_eq_true,
    ENNReal.ofReal_mul (abs_nonneg _)]
  apply add_le_add_left
  apply le_trans (b := ∫⁻ _u in Ioc R.first R.last, ENNReal.ofReal (D * Q.M) ∂ν)
  · exact setLIntegral_mono' measurableSet_Ioc fun u hu =>
      ENNReal.ofReal_le_ofReal (cap u ⟨hu.1.le,hu.2⟩)
  rw [setLIntegral_const,law _ _ le_rfl lr le_rfl,Tube.total,variation,
    ENNReal.ofReal_mul nd,mul_assoc]

namespace AxisProfiles

variable (A : AxisProfiles t L δ d)

def returns (T e : ℝ) (ν : ↥A.I → Measure ℝ) :=
  shortVariation A.F A.σ A.P (2 * T * e) ν univ

variable {A} (D : A.Ready W T e N γ ρ η κ)
include D

theorem Ready.law (fin : A.FiniteProfiles W T e) (hp : 0 < δ) :
    ∃ ν, VariationLaw A.F A.σ A.P (2 * T * e) ν := by
  have cont (i) : Continuous (shortValue A.F A.σ A.P (2 * T * e) i) := by
    have q := (D.fit i).continuous hp (A.σ i)
    exact continuous_const.min ((continuous_const.sub
      ((q.sub continuous_const).max continuous_const)).max continuous_const)
  choose ν law using fun i => time_measure (D.fit i).time (cont i) (fin.short i)
  refine ⟨ν,fun i => ⟨law i,?_⟩⟩
  have h := finite_ends (Q := ribbons A.F A.σ A.P (2 * T * e) i) (R := tasks A.P i)
    (law i) (D.fit i).time (D.fit i).weight.pos
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin.short i))
  infer_instance

theorem Ready.short_charge (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pe : 0 < e) (pn : 0 < N) (nt : 0 ≤ T)
    {ν : ↥A.I → Measure ℝ} (law : VariationLaw A.F A.σ A.P (2 * T * e) ν) :
    A.returns T e ν ≤ ENNReal.ofReal ((1 + γ) / (1 - 5 * γ)) * A.shortTotal T e +
      ENNReal.ofReal (25 * T * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) / N) := by
  obtain ⟨Y,S,schedule,mem⟩ := D.schedule
  have fee := axis_jump_cost (σ := A.σ) mem D.duration schedule hp hs D.start D.stop pe pn nt D.fit
  rw [Fintype.sum_prod_type] at fee
  have pm : 0 < 1 - 5 * γ := by linarith [D.small]
  have ratio := div_nonneg (show 0 ≤ 1 + γ by linarith [D.taper]) pm.le
  rw [returns,shortVariation,sum_apply,shortTotal,
    Finset.mul_sum]
  apply le_trans _ (add_le_add le_rfl fee)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h,_,mass,bound⟩ := (D.short i).2
  apply (physical_charge (ribbons A.F A.σ A.P (2 * T * e) i) (tasks A.P i) (ν i)
    (D.fit i).time (law i).1 ratio
    (fun u hu => width_ratio pm D.taper.le mass (bound _ ((D.fit i).sub hu)))).trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro side _
  let u := (A.P i).work.edge side
  let q := A.P i
  let p := i.val.piece
  change ENNReal.ofReal (|q.value A.F p.left (A.σ i) (2 * T * e) u| * _) ≤ _
  rw [abs_of_nonneg (show 0 ≤ q.value A.F p.left (A.σ i) (2 * T * e) u from
    (comparison_cap (by positivity) ..).1)]
  exact le_rfl

end AxisProfiles

end SquarePacking.SquareCovering.Sharp
