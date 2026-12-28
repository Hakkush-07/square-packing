module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReservedCharge
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalFields
import Mathlib.Tactic.Linarith

/-! # Splitting the reserve on a long window

Use the time measure from the physical high field without changing it.
The complementary low measure can be chosen on this single window.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real

variable {n : ℕ} {L δ ρ η κ B H μ : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} {R : Work} {ν : Measure ℝ} {A : Set Point}

theorem reserve_physical (ready : Q.Ready R ρ η κ B H) (ha : IsClosed A) :
    reserve Q R ν A ≤ Q.physicalMass R ν A := by
  apply portion_mass ha.measurableSet (covered_closed ha).measurableSet _ (fun _ ht => ht.2)
  intro t ht
  apply mass_fits ready.toBasic
  constructor <;> linarith only [ready.start,ready.stop,ht.1.1,ht.1.2]

/-- The low part costs at most its full variation, and is needed only
when a whole section of the tube is in the reserved region. -/
theorem split_reserve (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (ready : Q.Ready R ρ η κ B H) (fin : Q.total R ≠ ∞)
    (zero : Q.slope = 0) (id' : Q.transform = id)
    (l : R.first ≤ -2) (u : L + 2 ≤ R.last)
    (law : TimeMeasure ((highTube Q μ).value R) R.first R.last ν) :
    ∃ ω, TimeMeasure (Q.value R) R.first R.last ω ∧
      ∀ A : Set Point, IsClosed A → ∀ b : ℝ≥0∞,
        ((covered Q R A).Nonempty → ENNReal.ofReal Q.M * lowVariation Q R μ ≤ b) →
        reserve Q R ω A ≤ (highTube Q μ).physicalMass R ν A + b := by
  let low := fun t => min (Q.clipped R t) μ
  have idv : Q.value R = Q.clipped R := by unfold Tube.value profile; rw [id']; rfl
  have bv : BoundedVariationOn low (Icc R.first R.last) := by
    have full : eVariationOn (Q.value R) (Icc R.first R.last) ≠ ∞ := by
      intro e
      apply fin
      rw [Tube.total,variation,e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ready.weight.pos).ne']
    rw [idv,← variation_split _ μ] at full
    exact (ENNReal.add_ne_top.mp full).1
  have cont := ready.continuous (P.pinwheelCompletion_disjoint hl hl) hp
  rw [idv] at cont
  obtain ⟨ν₀,time⟩ := time_measure ready.timeOrder (cont.min (continuous_const (y := μ))) bv
  refine ⟨ν + ν₀,?_,?_⟩
  · intro a b la ab br
    rw [add_apply,law a b la ab br,time a b la ab br,idv,← variation_split (Q.clipped R) μ,add_comm]
    rfl
  intro A ha b fee
  let Y := covered Q R A
  have my : MeasurableSet Y := (covered_closed ha).measurableSet
  have est : ENNReal.ofReal Q.M * ν₀ (Y ∩ Ioc R.first R.last) ≤ b := by
    rcases Y.eq_empty_or_nonempty with e|some
    · simp [e]
    apply le_trans _ (fee some)
    apply mul_le_mul_right
    apply (measure_mono inter_subset_right).trans
    rw [time _ _ le_rfl ready.timeOrder le_rfl]
    exact eVariationOn.mono _ (subset_univ _)
  have ends (t) (out : t ≤ -2 ∨ L + 2 ≤ t) : Q.value R t = 0 := by
    rw [idv,Tube.clipped,Tube.patched_zero hl hp hs out,zero,sub_zero,abs_zero,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg ready.floor ready.weight.pos.le))]
  have high : ENNReal.ofReal Q.M * ν (Y ∩ Ioc R.first R.last) ≤
      (highTube Q μ).physicalMass R ν A := by
    apply le_trans _ (portion_mass (Q := highTube Q μ) (R := R) (ν := ν)
      ha.measurableSet my ?_ (fun _ ht => ht.2))
    · rw [Tube.withEnds,add_apply,Measure.restrict_apply my]
      exact mul_le_mul_right (le_add_right le_rfl) _
    intro t ht
    apply mass_fits ready.toBasic
    constructor <;> linarith only [ready.start,ready.stop,ht.1.1,ht.1.2]
  change ENNReal.ofReal Q.M * Q.withEnds R (ν + ν₀) Y ≤ _
  simp only [Tube.withEnds,ends _ (Or.inl l),ends _ (Or.inr u),abs_zero,ENNReal.ofReal_zero,
    zero_smul,add_zero,Measure.restrict_apply my,add_apply,mul_add]
  exact add_le_add high est

end SquarePacking.WastedSpace.SharpWaste.Gap
