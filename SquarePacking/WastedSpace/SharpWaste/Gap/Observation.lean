module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SmallWaste
import Mathlib.Tactic.Linarith

/-! # Local waste on a physical union of boxes

The product metric on Point makes the closed balls axis-aligned squares.
The deviation hypotheses may be checked on the observation region itself,
without first finding its uncovered subset.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool}
    {p q σ S η : ℝ}

variable {ι : Type} {w ε ζ θ : ℝ}

theorem box_cover (j : Bool) (x : ℝ) (I : Finset ι) (c : ι → Point) (d : ι → ℝ)
    {U : Set Point} (sub : U ⊆ ⋃ i ∈ I, Metric.closedBall (c i) (d i)) :
    BoxCover j (marginRegion x U) I (fun i => ((axis j).physical.symm (c i)).1)
      (fun i => ((axis j).physical.symm (c i)).2) (fun i => d i + (3 * x ^ 2 + 3)) := by
  have closed : IsClosed (⋃ i ∈ I, Metric.closedBall (c i) (d i)) :=
    isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall
  intro z t h
  rw [marginRegion,Metric.cthickening_eq_biUnion_closedBall U (by positivity)] at h
  obtain ⟨y,hy,dist⟩ := mem_iUnion₂.mp h
  obtain ⟨i,hi,near⟩ := mem_iUnion₂.mp (closure_minimal sub closed hy)
  refine ⟨i,hi,?_⟩
  have bound := (dist_triangle ((axis j).physical (z,t)) y (c i)).trans
    ((add_le_add (Metric.mem_closedBall.mp dist) (Metric.mem_closedBall.mp near)).trans_eq
      (add_comm _ _))
  rw [← (axis j).physical.symm.isometry.dist_eq,LinearIsometryEquiv.symm_apply_apply,
    Prod.dist_eq,max_le_iff] at bound
  simpa only [Real.dist_eq] using bound

theorem deviation_mono {U V : Set Point} (sub : U ⊆ V)
    (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q w a b : ℝ) :
    deviation f R j p q w U a b ≤ deviation f R j p q w V a b := by
  have le : Metric.cthickening w (marginRegion x U) ⊆ Metric.cthickening w (marginRegion x V) :=
    Metric.cthickening_subset_of_subset _ (Metric.cthickening_subset_of_subset _ sub)
  exact add_le_add (lintegral_mono_set le) (lintegral_mono_set le)

/-- The same test works on a measurable portion of a finite union of
physical boxes. Overlapping boxes count each uncovered point only once. -/
theorem RunBudget.observation_waste (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (ns : 0 ≤ σ) (sep : 2 * (q * (1 / x ^ 6)) < p) (pw : 0 < w)
    (lower : ∀ j, longFloor p q x w S η ε ≤ longDifference f R j p q w ∧
      restartFloor p q x w S η ζ ≤ restartDifference f R j p q w)
    (V : Set Point) (mv : MeasurableSet V)
    (I : Finset ι) (c : ι → Point) (d : ι → ℝ)
    (sub : V ⊆ ⋃ i ∈ I, Metric.closedBall (c i) (d i)) (v z : Bool → ℝ)
    (nt : 0 ≤ θ)
    (osc : ∀ j, deviation f R j p q w V (v j) (z j) ≤
      ENNReal.ofReal w * ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ)))
    (loss : fieldLoss x p q w S η ε ζ ≤ ENNReal.ofReal w * ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ)))
    (low : ∀ j, boxBill P δ x p σ j I (fun i => d i + (3 * x ^ 2 + 3)) ≤
      ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ))) :
    volume (V ∩ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ) ≤
      ENNReal.ofReal ((9 * σ + 8 * (2 + σ) * θ) * L ^ (3 / 5 : ℝ)) := by
  have holes : MeasurableSet (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ :=
    (MeasurableSet.iUnion fun i => (P.pinwheelCompletion i).isClosed_closedTile.measurableSet).compl
  exact budget.small_waste hl hp cap ns sep pw lower _ (mv.inter holes) inter_subset_right I
    (fun j i => ((axis j).physical.symm (c i)).1) (fun j i => ((axis j).physical.symm (c i)).2)
    (fun _ i => d i + (3 * x ^ 2 + 3)) (fun j => box_cover j _ _ _ _ (inter_subset_left.trans sub))
    v z nt (fun j => (deviation_mono inter_subset_left f R j _ _ _ _ _).trans (osc j)) loss low

end SquarePacking.WastedSpace.SharpWaste.Gap
