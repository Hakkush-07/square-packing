module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Tickets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport a lifetime along its two restart walls

Pulling back through the common order isomorphism preserves every
open intersection. This works in either coordinate direction.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {ι α : Type} {tile : ι → UnitSquare} {δ e N : ℝ}
    {Y : Batch e N} {S : Finset Life} {d : TransportDirection}
    {T : Tube tile δ} {Q : α → Tube tile δ} {z : Life}

structure Tracks (D : System) (d : TransportDirection) (T : Tube tile δ) (z : Life) : Prop where
  axis : T.d = d
  start : T.l = z.piece.born
  stop : T.r = z.stop
  walls : ∀ t, T.F.position t T.a = D.wall t z.piece.left ∧
    T.F.position t T.b = D.wall t z.piece.right

theorem ShortTube.tracks {n : ℕ} {L s U k t σ K J A ρ ξ D h γ : ℝ}
    {P : Packing (Fin n) L L}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {R : Tube P.pinwheelCompletion δ} {B : System}
    (launch : ShortTube F z.piece.left z.piece.right z.piece.born z.stop t σ
      K J A ρ ξ D h γ (e * U) k e R)
    (fit : Compatible F B U N e) : Tracks B d R z :=
  ⟨launch.axis,launch.start,launch.stop,by rw [fit.walls]; exact launch.walls⟩

theorem Tracks.label {D : System} (track : Tracks D d T z) {x t : ℝ} :
    (D.wall t x,t) ∈ T.region ↔ z.contains x t := by
  change T.l < t ∧ t < T.r ∧ T.F.position t T.a < D.wall t x ∧
    D.wall t x < T.F.position t T.b ↔ _
  rw [track.start,track.stop,(track.walls t).1,(track.walls t).2,
    (D.wall t).lt_iff_lt,(D.wall t).lt_iff_lt]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem tracked_parallel {D : System} (data : Partitioned S)
    (f : α ↪ ↥S) (tracks : ∀ i, Tracks D d (Q i) (f i).val) : Parallel Q := by
  rintro i j _ ⟨y,t⟩ p q
  obtain ⟨x,rfl⟩ := (D.wall t).surjective y
  exact f.injective (Subtype.ext (data _ (f i).property _ (f j).property x t
    ((tracks i).label.mp p) ((tracks j).label.mp q)))

theorem track_unique (data : Ledger Y S) (dis : Parallel Q) {i j : α} {w : Life}
    (hz : z ∈ S) (hw : w ∈ S) (lz : z.piece.born < z.stop) (lw : w.piece.born < w.stop)
    (left : Tracks Y.D d (Q i) z) (right : Tracks Y.D d (Q j) w)
    (same : z.piece = w.piece) : i = j := by
  obtain rfl := data.piece_unique hz hw lz lw same
  obtain ⟨x,a,b⟩ := exists_between (data.active _ hz).1
  obtain ⟨t,u,v⟩ := exists_between lz
  have hit : z.contains x t := ⟨⟨a,b⟩,u,v⟩
  exact dis i j (left.axis.trans right.axis.symm) _ (left.label.mpr hit) (right.label.mpr hit)

end SquarePacking.WastedSpace.SharpWaste.Spans
