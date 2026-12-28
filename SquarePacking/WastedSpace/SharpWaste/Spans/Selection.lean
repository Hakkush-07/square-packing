module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Drop
public import SquarePacking.WastedSpace.SharpWaste.Charging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Select the short pieces in one direction

Both the field and the comparison measure use the original family
of working intervals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}
variable {u : ℝ} {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) u}
variable [Fintype α] {long : α → Bool} {L m ε W k e ρ η κ Z : ℝ} {μ : α → Measure ℝ}

open Classical in
def shortSet (T : α → Tube tile δ) (long : α → Bool) (d : TransportDirection) :=
  Finset.univ.filter fun i => (T i).d = d ∧ long i = false

theorem mem_short {i : α} :
    i ∈ shortSet T long d ↔ (T i).d = d ∧ long i = false := by
  simp [shortSet]

theorem short_mass (T : α → Tube tile δ) (U : α → Work)
    (long : α → Bool) (μ : α → Measure ℝ) (d : TransportDirection) (B : Set Point) :
    (∑ i ∈ shortSet T long d, (T i).physicalMass (U i) (μ i) B) =
      movingMeasure T U long μ d B := by
  classical
  rw [shortSet,Finset.sum_filter,movingMeasure,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases b : (T i).d = d <;> cases long i <;> simp [b]

theorem short_pieces (dis : Parallel T)
    (ready : ∀ i, ∃ B H, (T i).Ready (U i) ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nk : 0 ≤ k) (ne : 0 < e)
    (sel : Selection T U long L m ε W k e) (d : TransportDirection) :
    Pieces (shortSet T long d) T U d (2 * k * e) := by
  refine ⟨?_,dis,fun i hi => (mem_short.mp hi).1,?_⟩
  · intro i _
    obtain ⟨_,_,r⟩ := ready i
    have w := r.wide.trans (r.room _ r.anchor)
    rw [Tube.width,(T i).F.initial,(T i).F.initial] at w
    linarith
  intro i hi
  obtain ⟨_,_,r⟩ := ready i
  exact data_of_ready r hd hp hs (by positivity) (sel.short i (mem_short.mp hi).2)

omit [Fintype α] in
theorem selected_finite
    (ready : ∀ i, ∃ B H, (T i).Ready (U i) ρ η κ B H)
    (fin : ∀ i, (T i).total (U i) ≠ ∞)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i)) (i : α) :
    SFinite ((T i).withEnds (U i) (μ i)) := by
  obtain ⟨_,_,r⟩ := ready i
  have := finite_ends (law i) r.timeOrder r.weight.pos (fin i)
  infer_instance

theorem flow_speed
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection) (p : Point) :
    |d.sectionVelocity (capVelocity tile δ) p| ≤ 2 * δ := by
  have h := ((field_regular hd hp hs).2.2 (d.physical p)).2
  cases d <;> simpa [TransportDirection.sectionVelocity,TransportDirection.physical] using h

end SquarePacking.WastedSpace.SharpWaste.Spans
