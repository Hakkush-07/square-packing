module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SplitReserve
public import SquarePacking.WastedSpace.SharpWaste.Gap.LowProjection
import Mathlib.Tactic.Linarith

/-! # The original measures on the long cells and their low bills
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

variable {U : Set Point}

/-- Use the same physical region for both orientations, permitting
different covers in their respective section coordinates. -/
def BoxCover {ι : Type} (j : Bool) (U : Set Point) (I : Finset ι) (a t d : ι → ℝ) :=
  ∀ z u, (axis j).physical (z,u) ∈ U → ∃ k ∈ I, |z - a k| ≤ d k ∧ |u - t k| ≤ d k

open Classical in
def marked (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (U : Set Point) :=
  Finset.univ.filter fun i : ↥(f j).grid =>
    (covered ((f j).large i) (gridWork f R j i) U).Nonempty

theorem marked_iff {i : ↥(f j).grid} :
    i ∈ marked f R j U ↔ (covered ((f j).large i) (gridWork f R j i) U).Nonempty := by
  classical
  simp [marked]

theorem RunBudget.marked_box (budget : RunBudget f R p q S σ η)
    {ι : Type} {I : Finset ι} {a t d : ι → ℝ} (cover : BoxCover j U I a t d)
    (i : ↥(f j).grid) (hi : i ∈ marked f R j U) : MeetsBox f j I a t d i := by
  obtain ⟨u,live,full⟩ := marked_iff.mp hi
  obtain ⟨_,_,ready⟩ := budget.2.2.2.1.1
  obtain ⟨B,H,r'⟩ := ready ⟨j,.inl i⟩
  let Q := (f j).large i
  change Q.Ready (gridWork f R j i) ρ _ _ B H at r'
  have mem : u ∈ Icc Q.l Q.r := by
    constructor <;> linarith only [live.1,live.2,r'.start,r'.stop]
  have info := (f j).retained.tube i
  let z := Q.F.position u Q.a + 1
  have point : z ∈ strip Q u := by
    have room := r'.room u mem
    unfold Tube.width at room
    change Q.F.position u Q.a < z ∧ z < Q.F.position u Q.b
    unfold z
    constructor <;> linarith only [room,r'.wide]
  have inside := full z point
  rw [info.axis] at inside
  obtain ⟨b,hb,hx,ht⟩ := cover _ _ inside
  change u ∈ Icc ((f j).large i).l ((f j).large i).r at mem
  rw [info.start,info.stop] at mem
  exact ⟨b,hb,u,mem,z,⟨point.1.le,point.2.le⟩,hx,ht⟩

/-- At launch the width is exactly x². Thus the reserve carries at most
one low bill, with no enlargement factor in its coefficient. -/
theorem RunBudget.cell_reserve (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (i : ↥(f j).grid) (ν : Measure ℝ)
    (law : TimeMeasure ((highGrid f j (1 / x ^ 7) i).value (gridWork f R j i))
      (gridWork f R j i).first (gridWork f R j i).last ν) :
    let Q := (f j).large i
    let V := gridWork f R j i
    ∃ ω, TimeMeasure (Q.value V) V.first V.last ω ∧
      ∀ U : Set Point, IsClosed U → ∀ b : ℝ≥0∞,
        (i ∈ marked f R j U → lowBill f R j i ≤ b) →
        reserve Q V ω U ≤ (highGrid f j (1 / x ^ 7) i).physicalMass V ν U + b := by
  intro Q V
  obtain ⟨start,stop,adj,⟨⟨e,c,ready⟩,fin,_⟩,_⟩ := budget
  obtain ⟨B,H,good⟩ := ready ⟨j,.inl i⟩
  change Q.Ready V ρ e c B H at good
  have chosen := adj ⟨j,.inl i⟩
  change Adjusted ((f j).large i) V at chosen
  have info := (f j).retained.tube i
  have low := chosen.1.2
  have hi := chosen.2.1
  rw [info.start] at low
  rw [info.stop] at hi
  obtain ⟨ω,measure,control⟩ := split_reserve hl hp hs good (fin ⟨j,.inl i⟩)
    info.slope info.transform (by linarith) (by linarith) law
  have size : Q.M ≤ x ^ 2 := by
    have live : s ∈ Icc Q.l Q.r := by
      have time := good.time
      unfold Q at time ⊢
      rw [info.start] at time ⊢
      exact ⟨le_rfl,by linarith⟩
    have le := mass_fits good.toBasic live
    unfold Q at le
    rw [Tube.width,info.left,info.right,info.pos,TransverseFlow.initial,
      TransverseFlow.initial,cell_width] at le
    exact le
  refine ⟨ω,measure,fun U hu b charge => control U hu b ?_⟩
  intro touched'
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal size) _).trans
    (charge (marked_iff.mpr touched'))

end SquarePacking.WastedSpace.SharpWaste.Gap
