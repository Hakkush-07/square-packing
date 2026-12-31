module

public import SquarePacking.SquareCovering.Sharp.ReflectedTrace
public import SquarePacking.SquareCovering.Sharp.SelectedPayment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation and endpoint masses in the two coordinate systems -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t u : Fin n → UnitSquare} {L δ s r W T e N γ ρ η κ μ : ℝ}
  {V : AxisProfiles t L δ .vertical} {H : AxisProfiles u L δ .horizontal}

/-- Same labels, weights, floors and slabs. The fitted slope changes sign. -/
inductive Exchange (t u : Fin n → UnitSquare) (L δ : ℝ) :
    AxisProfiles t L δ .vertical → AxisProfiles u L δ .horizontal → Prop where
  | mk {s r : ℝ} {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
      {G : Finset ℤ} {I : Finset Life} {σ : ↥I → ℝ} {Q : ↥G → WindowProfile}
      {P : ↥I → WindowProfile} (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) :
      Exchange t u L δ ⟨s,r,F,G,I,σ,Q,P⟩ ⟨s,r,reflectedFlow eq hp hs F,G,I,-σ,Q,P⟩

namespace Exchange

theorem raw {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (Q : WindowProfile) (a b : ℝ) :
    Q.rawError (reflectedFlow eq hp hs F) a (-b) = Q.rawError F a b := by
  funext v
  have mean : Q.mean (reflectedFlow eq hp hs F) a v = -Q.mean F a v := by
    unfold WindowProfile.mean wallMean weightedMean
    rw [← neg_div, ← integral_neg]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    dsimp only
    rw [← mul_neg]
    congr 1
    change (vector u L δ (F.position v a + x,v).swap).re = -(vector t L δ (F.position v a+x,v)).re
    rw [eq, reflect_re hp, Prod.swap_swap]
  rw [WindowProfile.rawError, WindowProfile.rawError, mean,neg_sub_neg,abs_sub_comm]

theorem clip {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (Q : WindowProfile) (a : ℝ) :
    Q.clipped (reflectedFlow eq hp hs F) a = Q.clipped F a := by
  have h := raw (F := F) eq hp hs Q a 0
  rw [neg_zero] at h
  funext v
  rw [WindowProfile.clipped,WindowProfile.uncut,h]
  rfl

theorem valEq {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (Q : WindowProfile) (a b k : ℝ) :
    Q.value (reflectedFlow eq hp hs F) a (-b) k = Q.value F a b k := by
  funext v
  simp only [WindowProfile.value,comparison,abs_neg,WindowProfile.uncut,raw eq hp hs]

theorem costs (h : Exchange t u L δ V H) (W μ : ℝ) :
    V.lowCost W μ = H.lowCost W μ ∧ V.highCost W μ = H.highCost W μ := by
  cases h with
  | mk eq hp hs =>
    simp only [AxisProfiles.lowCost,AxisProfiles.highCost,AxisProfiles.upperVar,WindowProfile.low,
      clip eq hp hs,and_self]

theorem measure (h : Exchange t u L δ V H) {ν : ↥V.I → Measure ℝ}
    (law : VariationLaw V.F V.σ V.P (2 * T * e) ν) :
    ∃ ν', VariationLaw H.F H.σ H.P (2 * T * e) ν' ∧ V.returns T e ν = H.returns T e ν' := by
  cases h with
  | @mk s r F G I σ Q P eq hp hs =>
    let R := reflectedFlow eq hp hs F
    have value (i : ↥I) : shortValue R (-σ) P (2*T*e) i = shortValue F σ P (2*T*e) i :=
      valEq eq hp hs _ _ _ _
    have ends (i : ↥I) : (ribbons R (-σ) P (2*T*e) i).withEnds (tasks P i) (ν i) =
        (ribbons F σ P (2*T*e) i).withEnds (tasks P i) (ν i) := by
      have same : (ribbons R (-σ) P (2*T*e) i).value (tasks P i) =
          (ribbons F σ P (2*T*e) i).value (tasks P i) := value i
      rw [Tube.withEnds,Tube.withEnds,same]
    refine ⟨ν,fun i => ⟨?_,?_⟩,?_⟩
    · exact (value i).symm ▸ (law i).1
    · exact (ends i).symm ▸ (law i).2
    · change shortVariation F σ P (2*T*e) ν univ = shortVariation R (-σ) P (2*T*e) ν univ
      rw [shortVariation,shortVariation,sum_apply,sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Tube.physicalMass,Tube.physicalMass,ends,
        Measure.map_apply (f := fun p : Point => (ribbons F σ P (2*T*e) i).d.physical p.swap)
          ((ribbons F σ P (2*T*e) i).d.physical.continuous.measurable.comp
          measurable_swap) MeasurableSet.univ,
        Measure.map_apply (f := fun p : Point => (ribbons R (-σ) P (2*T*e) i).d.physical p.swap)
          ((ribbons R (-σ) P (2*T*e) i).d.physical.continuous.measurable.comp
          measurable_swap) MeasurableSet.univ,preimage_univ,preimage_univ]
      rfl

end Exchange

end SquarePacking.SquareCovering.Sharp
