module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Opposite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical comparison field

Extend every piece by zero at inactive times. The labels of its two
walls in any flow with the same velocity are constant, even if that
flow was started on a different section.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ velField reading} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}
variable {u : ℝ} {F : TransverseFlow (d.sectionVelocity velField) u}

def move {v : Point → ℝ} {u : ℝ} (F : TransverseFlow v u) (t s x : ℝ) :=
  F.position s (F.label (x,t))

def strip (Q : Tube tile δ velField reading) (t : ℝ) :=
  Ioo (Q.F.position t Q.a) (Q.F.position t Q.b)

def field (S : Finset α) (T : α → Tube tile δ velField reading) (U : α → Work) (t x : ℝ) :=
  ∑ i ∈ S, (strip (T i) t).indicator (fun _ => trace (T i) (U i) t) x

theorem wall_move {w : ℝ} (G : TransverseFlow v w) (cv : ContDiff ℝ 1 v)
    {f : ℝ → ℝ} (traj : ∀ t, HasDerivAt f (v (f t, t)) t) (t s : ℝ) :
    move G t s (f t) = f s := by
  let q := fun t => (f t,t)
  have dz (r) : HasDerivAt (G.label ∘ q) 0 r := by
    have dq : HasDerivAt q (v (f r,r), (1 : ℝ)) r := (traj r).prodMk (hasDerivAt_id' _)
    have h := (G.hasFDerivAt_label cv (q r)).comp_hasDerivAt r dq
    simpa [inverseLabelDifferential, q] using h
  have eq := is_const_of_deriv_eq_zero (fun r => (dz r).differentiableAt)
    (fun r => (dz r).deriv) t s
  change G.label (f t,t) = G.label (f s,s) at eq
  rw [move,eq]
  exact G.position_label (f s,s)

theorem move_strip (G : TransverseFlow (d.sectionVelocity velField) u)
    (cv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (axis : Q.d = d) (t s x : ℝ) : move G t s x ∈ strip Q s ↔ x ∈ strip Q t := by
  have eq (a : ℝ) : move G t s (Q.F.position t a) = Q.F.position s a := by
    apply wall_move G cv (f := fun r => Q.F.position r a) _ t s
    intro r
    simpa only [axis] using Q.F.velocity r a
  have sm : StrictMono (move G t s) := by
    intro a b lt
    apply G.strictMono_position
    apply (G.strictMono_position t).lt_iff_lt.mp
    simpa only [G.position_label (a,t),G.position_label (b,t)] using lt
  rw [strip,mem_Ioo,← eq,← eq,sm.lt_iff_lt,sm.lt_iff_lt]
  rfl

theorem Pieces.moved (p : Pieces S T U d K)
    (cv : ContDiff ℝ 1 (d.sectionVelocity velField)) (t s x : ℝ) :
    field S T U s (move F t s x) =
      ∑ i ∈ S, (strip (T i) t).indicator (fun _ => trace (T i) (U i) s) x := by
  apply Finset.sum_congr rfl
  intro i hi
  have e := move_strip F cv (p.axis i hi) t s x
  by_cases b : x ∈ strip (T i) t
  · rw [indicator_of_mem b, indicator_of_mem (e.mpr b)]
  rw [indicator_of_notMem b,indicator_of_notMem (mt e.mp b)]

end SquarePacking.WastedSpace.SharpWaste.Spans
