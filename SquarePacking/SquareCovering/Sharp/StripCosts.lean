module

public import SquarePacking.SquareCovering.Sharp.SectionSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrate the comparison error on the actual live strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α K C : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

def stripCost (F : TransverseFlow (TransportDirection.vertical.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K C : ℝ)
    (i : ↥I) (z : Point) :=
  (Icc (P i).work.first (P i).work.last).indicator
    (fun v => (strip (ribbons F σ P K i) v).indicator
      (fun _ => ENNReal.ofReal (shortError F σ P C i v)) z.1) z.2

theorem Selected.strip_cost (sel : Selected F S I σ U α e T)
    (schedule : CoverSchedule F r U Y S) (fit : OnLife F P)
    (hp : 0 < δ) (pu : 0 < U) (nc : 0 ≤ C) (K : ℝ) (i : ↥I) :
    Measurable (stripCost F σ P K C i) ∧
      (∫⁻ z, stripCost F σ P K C i z) ≤ ENNReal.ofReal
        (3 * U * ∫ v in Icc (P i).work.first (P i).work.last, shortError F σ P C i v) := by
  let Q := ribbons F σ P K i
  let f := shortError F σ P C i
  have cp : Continuous f := (fit i).error_cont hp
  have nn (v) : 0 ≤ f v := WindowProfile.error_pos nc
  have ms : MeasurableSet {z : Point | z.1 ∈ strip Q z.2} :=
    (measurableSet_lt ((Q.F.continuous_trajectory _).measurable.comp measurable_snd)
      measurable_fst).inter (measurableSet_lt measurable_fst
        ((Q.F.continuous_trajectory _).measurable.comp measurable_snd))
  have m : Measurable (stripCost F σ P K C i) := by
    have mt : MeasurableSet {z : Point | z.2 ∈ Icc (P i).work.first (P i).work.last} :=
      measurable_snd measurableSet_Icc
    exact (((cp.measurable.comp measurable_snd).ennreal_ofReal).indicator ms).indicator mt
  refine ⟨m, ?_⟩
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ m.aemeasurable, ENNReal.ofReal_mul
    (by positivity), ofReal_integral_eq_lintegral_ofReal cp.integrableOn_Icc (ae_of_all _ nn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro v
  by_cases ht : v ∈ Icc (P i).work.first (P i).work.last
  · simp only [stripCost, strip, indicator_of_mem ht, lintegral_indicator measurableSet_Ioo,
      setLIntegral_const, Real.volume_Ioo]
    rw [mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (schedule.fit.width (schedule.data.active _ (sel.mem i)) ((fit i).sub ht)).2) _
  simp [stripCost, ht]

/-- A single null set handles all moving side boundaries at once. -/
theorem open_ribbons (F : TransverseFlow (TransportDirection.vertical.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ) :
    ∃ X : Set Point, MeasurableSet X ∧ volume X = 0 ∧
      ∀ z ∉ X, ∀ i : ↥I, touches F i.val z → z.1 ∈ strip (ribbons F σ P K i) z.2 := by
  let a i := fun v => F.position v (ribbons F σ P K i).a
  let b i := fun v => F.position v (ribbons F σ P K i).b
  let side (u : ℝ → ℝ) := {z : Point | z.1 = u z.2}
  have left (i) : MeasurableSet (side (a i)) ∧ volume (side (a i)) = 0 :=
    wall_null (F.continuous_trajectory _).measurable
  have right (i) : MeasurableSet (side (b i)) ∧ volume (side (b i)) = 0 :=
    wall_null (F.continuous_trajectory _).measurable
  refine ⟨⋃ i, side (a i) ∪ side (b i), MeasurableSet.iUnion fun i =>
    (left i).1.union (right i).1, measure_iUnion_null fun i =>
    measure_union_null (left i).2 (right i).2, ?_⟩
  intro z hz i h
  have out : z ∉ side (a i) ∪ side (b i) := fun m => hz (mem_iUnion.mpr ⟨i,m⟩)
  exact ⟨lt_of_le_of_ne h.2.1 (fun e => out (.inl e.symm)),
    lt_of_le_of_ne h.2.2 (fun e => out (.inr e))⟩

end SquarePacking.SquareCovering.Sharp
