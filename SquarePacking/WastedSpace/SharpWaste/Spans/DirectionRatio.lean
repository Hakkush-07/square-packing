module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CrossPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exception for both phase shifts on either axis

The shift can be specified after the board and the direction.
At the sampled point only the unscaled magnitude is tested.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

def timeCoord (L : ℝ) (d : TransportDirection) (t : ℝ) := (coords L d (0,t)).2

theorem time_preserving (L : ℝ) (d : TransportDirection) :
    MeasurePreserving (timeCoord L d) volume volume := by
  cases d with
  | vertical => exact MeasurePreserving.id _
  | horizontal => exact (volume : Measure ℝ).measurePreserving_sub_left L

theorem direction_ratio {M α : ℝ} (hm : 1 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧ ∀ {x : ℝ}, X ≤ x → ∀ {n : ℕ}
      (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ M * x ^ 18 →
      ∀ {δ h : ℝ}, 1 / x ^ 7 ≤ δ / 2 → δ ≤ slopeCutoffAngle → |h| ≤ x ^ 12 →
      ∀ d : TransportDirection,
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (K * x ^ 29) ∧
      ∀ y ∈ Icc 0 (x ^ 30), y ∉ U →
        ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (x ^ 21) ∧
        ∀ t ∈ Icc 0 (x ^ 30), t ∉ V → ∀ {T : ℝ}, (T + α) * (1 / x ^ 12) ≤ δ / 2 →
          magnitude P.pinwheelCompletion δ d (y,t) ∈
            Icc (3 * α * (1 / x ^ 12)) (T * (1 / x ^ 12)) →
          ∀ s ∈ ({h, -h} : Set ℝ),
          crossError P.pinwheelCompletion δ d y t s ≤
            1 / x ^ 3 + 2 * Real.pi * T ^ 2 * (1 / x ^ 12) := by
  obtain ⟨K,X,pk,bx,get⟩ := straight_ratio M α hm ha ha'
  refine ⟨K,X,pk,bx,?_⟩
  intro x big n P waste δ h low cap size d
  have hl : 0 ≤ x ^ 30 := by positivity
  obtain ⟨U,mu,cu,ok⟩ := get big (sectionBoard P d) waste low cap size
  refine ⟨U,mu,cu,?_⟩
  intro y hy uy
  obtain ⟨V,mv,cv,good⟩ := ok y hy uy
  have pres := time_preserving (x ^ 30) d
  refine ⟨timeCoord (x ^ 30) d ⁻¹' V,pres.measurable mv,?_,?_⟩
  · rw [pres.measure_preimage mv.nullMeasurableSet]
    exact cv
  intro t ht out T cut band s hs
  have ht' : timeCoord (x ^ 30) d t ∈ Icc 0 (x ^ 30) := by
    cases d
    · exact ht
    · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have eq : coords (x ^ 30) d (y,t) = (y,timeCoord (x ^ 30) d t) := by cases d <;> rfl
  rw [coords_error P hl,eq]
  apply good _ ht' out cut
  · rw [← eq,coords_cap]
    exact band
  · cases d
    · exact hs
    · simp only [mem_insert_iff,mem_singleton_iff] at hs
      rcases hs with rfl|rfl <;> simp [orient]

end SquarePacking.WastedSpace.SharpWaste.Spans
