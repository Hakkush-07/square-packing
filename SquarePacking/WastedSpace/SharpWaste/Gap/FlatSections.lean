module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlatArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning to the sampling column from an interior tube -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open TraceGrid

/-- A point in a return tube lies between the first and last sampled
paths. Its label therefore meets the sampling column on the board. -/
theorem tube_section {β D' shift radius err W pad width : ℝ} {k' : ℕ} {U : Set ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (pair : TransversePair (f true).flow (f false).flow) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (px : 0 < x) (pg : 0 < g)
    (near : g * |stride * v| ≤ radius * x ^ 12)
    (pos : 0 < D') (small : 196 * |β| ≤ 1) (narrow : 16 * D' < g * |stride * v| / 4)
    (dir : |shift| ≤ D') (slow : ∀ z, |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * |β|)
    {k : ℕ × ℕ} (row : k.1 ∈ Msh.nodes.wholeStarts ∪ Msh.gaps) (nz : k.1 ≠ 0)
    {z : Point} (mem : z ∈ tube D' shift β k.2 (Msh.traceHeight D' k))
    (hz : z.1 ∈ Icc 0 L) :
    (f false).flow.position y ((f false).flow.label z.swap) ∈ Icc 0 L := by
  let G := (f false).flow
  let c := Msh.labelsAt
  let F := fun i => G.position z.1 (c i)
  have first : 0 ∈ insert Msh.nodes.m (Msh.nodes.wholeStarts ∪ Msh.gaps) := by
    rw [← Msh.nodes.coarse_first]
    exact Msh.nodes.coarse.mem 0
  have last : k.1 < Msh.nodes.m := by
    rcases Finset.mem_union.mp row with h|h
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
  have dist (j) (hj : j ∈ insert Msh.nodes.m (Msh.nodes.wholeStarts ∪ Msh.gaps))
      (ne : k.1 ≠ j) : 16 * D' < |F k.1 - F j| :=
    narrow.trans_le (Msh.block_spacing ready pair board test step px pg near
      (Finset.mem_insert_of_mem row) hj ne hz)
  have lo := dist _ first nz
  have hi := dist _ (Finset.mem_insert_self ..) last.ne
  have close : |z.2 - F k.1| ≤ 8 * D' := near_leaf (G := G) slow dir small mem
  have order := G.strictMono_position z.1
  have route (i j) (left : F i ≤ z.2) (right : z.2 ≤ F j) :
      G.position y (G.label z.swap) ∈ Icc 0 L := by
    have eq : G.position z.1 (G.label z.swap) = z.2 := G.position_label z.swap
    rw [← eq] at left right
    have monotone := (G.strictMono_position y).monotone
    exact ⟨((Msh.retained i).2.1 y hy).1.trans (monotone (order.le_iff_le.mp left)),
      (monotone (order.le_iff_le.mp right)).trans ((Msh.retained j).2.1 y hy).2⟩
  rcases Msh.ordered with up|down
  · have inc : Monotone F := order.monotone.comp up
    rw [abs_of_nonneg (sub_nonneg.mpr (inc (Nat.zero_le _)))] at lo
    rw [abs_of_nonpos (sub_nonpos.mpr (inc last.le))] at hi
    exact route 0 Msh.nodes.m (by linarith [(abs_le.mp close).1])
      (by linarith [(abs_le.mp close).2])
  have dec : Antitone F := order.monotone.comp_antitone down
  rw [abs_of_nonpos (sub_nonpos.mpr (dec (Nat.zero_le _)))] at lo
  rw [abs_of_nonneg (sub_nonneg.mpr (dec last.le))] at hi
  exact route Msh.nodes.m 0 (by linarith [(abs_le.mp close).1])
    (by linarith [(abs_le.mp close).2])

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
