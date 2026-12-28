module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightRegion
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical high variation of a long window
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L δ μ ρ η κ B H D : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} {R : Work}

/-- Keep the same walls and work interval. Only the profile is changed. -/
def highTube (Q : Tube P.pinwheelCompletion δ) (μ : ℝ) : Tube P.pinwheelCompletion δ :=
  {Q with transform := cut μ}

theorem high_continuous (hl : 0 ≤ L) (hp : 0 < δ) (r : Q.Ready R ρ η κ B H)
    (id' : Q.transform = id) : Continuous ((highTube Q μ).value R) := by
  have c := r.continuous (P.pinwheelCompletion_disjoint hl hl) hp
  have eq : Q.value R = Q.clipped R := by unfold Tube.value profile; rw [id']; rfl
  rw [eq] at c
  exact (c.sub continuous_const).max continuous_const

/-- A long window starts and ends in the exterior. Therefore its
physical high variation has no endpoint cost. -/
theorem high_measure (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (r : Q.Ready R ρ η κ B H) (fin : Q.total R ≠ ∞)
    (zero : Q.slope = 0) (id' : Q.transform = id)
    (l : R.first ≤ -2) (u : L + 2 ≤ R.last) (nm : 0 ≤ μ)
    (wide : ∀ t ∈ Icc R.first R.last, Q.width t ≤ D) :
    let T := highTube Q μ
    ∃ ν : Measure ℝ, TimeMeasure (T.value R) R.first R.last ν ∧ SFinite (T.withEnds R ν) ∧
      T.physicalMass R ν univ ≤ ENNReal.ofReal D * eVariationOn (T.value R) univ := by
  let T := highTube Q μ
  have finite : eVariationOn (Q.value R) (Icc R.first R.last) ≠ ∞ := by
    intro e
    apply fin
    rw [Tube.total,variation,e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr r.weight.pos).ne']
  rw [← Tube.long_split hl hp hs r.toBasic zero id' l u μ] at finite
  have global : eVariationOn (T.value R) univ ≠ ∞ := (ENNReal.add_ne_top.mp finite).2
  have bv : BoundedVariationOn (T.value R) (Icc R.first R.last) :=
    ne_top_of_le_ne_top global (eVariationOn.mono _ (subset_univ _))
  obtain ⟨ν,law⟩ := time_measure r.timeOrder (high_continuous hl hp r id') bv
  have ft : T.total R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top bv
  have := finite_ends law r.timeOrder r.weight.pos ft
  refine ⟨ν,law,inferInstance,?_⟩
  have ends (t) (out : t ≤ -2 ∨ L + 2 ≤ t) : T.value R t = 0 := by
    change cut μ (Q.clipped R t) = 0
    rw [Tube.clipped,Tube.patched_zero hl hp hs out,zero,sub_zero,abs_zero,cut,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg r.floor r.weight.pos.le)),
      max_eq_right (sub_nonpos.mpr nm)]
  have jumps (b : Bool) : T.jump R b = 0 := by
    cases b <;> simp [Tube.jump,Work.edge,ends _ (.inl l),ends _ (.inr u)]
  change T.physicalMass R ν univ ≤ _
  rw [Tube.physical_total,Fintype.sum_bool,jumps,jumps,add_zero,add_zero]
  exact (Tube.interior_bound r.timeOrder law wide).trans
    (mul_le_mul_right (eVariationOn.mono _ (subset_univ _)) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
