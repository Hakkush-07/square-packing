module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Travels and the common endpoint of a pair

Both paths stay within the sample's plateau at every comparison
time. In particular the transverse coordinate at either outer
section is inside the board's coordinate interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

def remote (L : ℝ) (right : Bool) : ℝ := if right then L + 5 else -5

theorem PathData.near (data : PathData f u cost S G x y a p σ H)
    (buffer : 2 * x ^ 12 ≤ L / x ^ 9) (sp : p ≤ x ^ 12)
    {z t : ℝ} (near : |t - z| ≤ p) (l : ℝ) :
    |move f.flow y l t - z| ≤ L / x ^ 9 := by
  let b := f.flow.label (t,y)
  have eq : f.flow.position y b = t := f.flow.position_label (t,y)
  have n := data.travel b y
  rw [eq] at n
  have small : 2 * p ≤ L / x ^ 9 := by linarith only [buffer,sp]
  change |f.flow.position l b - z| ≤ _
  apply (abs_sub_le _ b _).trans
  rw [abs_sub_comm b z]
  apply (add_le_add (data.travel b l) (abs_sub_le z t b)).trans
  rw [abs_sub_comm z t]
  linarith only [n,small,near]

theorem PathData.at_end (data : PathData f u cost S G x y a p σ H)
    (line : SampleLine u g w S x a b T η ε σ L (L / x ^ 9)) (buffer : 2 * x ^ 12 ≤ L / x ^ 9)
    (sp : p ≤ x ^ 12) {z t : ℝ} (hz : z ∈ G) (near : |t - z| ≤ p)
    (right : Bool) :
    let l := remote L right
    phaseSection P.pinwheelCompletion d l (move f.flow y l t) =
      if right then gridPhase L else 1 := by
  have end' (l) : move f.flow y l t ∈ Icc 0 L := by
    obtain ⟨lo,hi⟩ := abs_le.mp (data.near buffer sp near l)
    have up := line.inside (data.subset hz)
    exact ⟨by linarith [up.1],by linarith [up.2]⟩
  have hl := (end' y).1.trans (end' y).2
  cases right
  · exact left_phase P hl d (end' _)
  exact right_phase P hl d (end' _)

theorem PathData.at_plateau (data : PathData f u cost S G x y a p σ H)
    (line : SampleLine u g w S x a b T η ε σ L (L / x ^ 9)) (ph : 0 < η)
    (px : 2 ≤ x) (buffer : 2 * x ^ 12 ≤ L / x ^ 9) (sp : p ≤ x ^ 12)
    {z t : ℝ} (hz : z ∈ G) (near : |t - z| ≤ p) (l : ℝ) :
    (0 ≤ u z ∧ mask (η / x ^ 12) u (move f.flow y l t) = 1) ∨
      (u z < 0 ∧ mask (η / x ^ 12) (-u) (move f.flow y l t) = 1) :=
  line.plateau (by linarith) ph (data.subset hz) (data.near buffer sp near l)

end SquarePacking.WastedSpace.SharpWaste.Spans
