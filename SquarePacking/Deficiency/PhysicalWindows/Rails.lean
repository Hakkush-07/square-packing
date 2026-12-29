module

public import SquarePacking.Deficiency.PhysicalWindows.LongGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both long families and the mask on short anchors -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

structure Rails {α : Type*} (Q : α → Tube tile δ) (l r U K J A ρ ξ D h : ℝ) : Prop where
  parallel : Parallel Q
  input : ∀ i, LongInput (Q i) K J A ρ ξ D h
  times : ∀ i, (Q i).l = l ∧ (Q i).r = r
  clearance : ∀ i, ∀ t ∈ Icc l r,
    (Q i).F.position t ((Q i).a - 2 * U) + U ≤ (Q i).F.position t (Q i).a

variable {l r U K J A ρ ξ D h : ℝ}

theorem Grid.rails {n : ℕ} {L W M e α β γ : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {S : Finset ℤ} {T : ↥S → Tube P.pinwheelCompletion δ}
    (G : Grid F r W U M e α β K J A ρ ξ D h γ S T) (small : 2 * β ≤ U) :
    Rails T l r U K J A ρ ξ D h := by
  exact ⟨G.parallel, fun i => ⟨(G.tube i).slope, 1, _, (G.tube i).scaled⟩,
    fun i => ⟨(G.tube i).start, (G.tube i).stop⟩, fun i _ ht => G.clearance small i ht⟩

variable {α β : Type*} {T : α → Tube tile δ} {S : β → Tube tile δ}

theorem Rails.pair (V : Rails T l r U K J A ρ ξ D h) (H : Rails S l r U K J A ρ ξ D h)
    (axes : ∀ i j, (T i).d ≠ (S j).d) : Rails (Sum.elim T S) l r U K J A ρ ξ D h := by
  refine ⟨?_, Sum.rec V.input H.input, Sum.rec V.times H.times, Sum.rec V.clearance H.clearance⟩
  rintro (i | i) (j | j) d p a b
  · exact congrArg Sum.inl (V.parallel i j d p a b)
  · exact (axes i j d).elim
  · exact (axes j i d.symm).elim
  exact congrArg Sum.inr (H.parallel i j d p a b)

/-- Positions in the section plane that may start a short step. -/
def free (T : α → Tube tile δ) (l r U : ℝ) (d : TransportDirection) (z : Point) : Prop :=
  z.2 ∈ Icc l r ∧ ∀ i, (T i).d = d →
    z.1 ∉ Ioo ((T i).F.position z.2 ((T i).a - 2 * U)) ((T i).F.position z.2 (T i).b)

structure Step (Q : Tube tile δ) (U H : ℝ) : Prop where
  start : Q.anchor = Q.l
  width : Q.b - Q.a = U
  stop : Q.r = Q.l + H
  slope : Q.slope = 0
  transform : Q.transform = id

def step (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (z : Point)
    (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) z.2)
    (w : ℝ → ℝ) (U H D m L ξ b : ℝ) : Tube tile δ :=
  ⟨d, z.2, F, z.1, z.1 + U, z.2, z.2 + H, w, D, U * m, L, 0, m * ξ * b, id⟩

theorem step_spec (d : TransportDirection) (z : Point)
    (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) z.2)
    (w : ℝ → ℝ) (U H D m L ξ b : ℝ) : Step (step tile δ d z F w U H D m L ξ b) U H :=
  ⟨rfl, add_sub_cancel_left .., rfl, rfl, rfl⟩

variable {H : ℝ}

theorem Step.initial (g : Step Q U H) (x : ℝ) : Q.F.position Q.l x = x := by
  rw [← g.start, Q.F.initial]

theorem Step.span (g : Step Q U H) : Q.width Q.l = U := by
  rw [Tube.width, g.initial, g.initial, g.width]

theorem Rails.lattice (R : Rails T l r U K J A ρ ξ D h)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pu : 0 < U) (ph : 0 < H)
    (steps : ∀ j, Step (S j) U H)
    (mask : ∀ j, free T l r U (S j).d ((S j).a, (S j).l))
    (X Y : TransportDirection → ℝ) (m n : β → ℤ)
    (once : ∀ i j, (S i).d = (S j).d → m i = m j → n i = n j → i = j)
    (time : ∀ j, (S j).l = Y (S j).d + n j * H)
    (start : ∀ j, (S j).a = X (S j).d + m j * U) :
    Parallel (Sum.elim T S) := by
  have short := lattice_parallel hd hp hs pu ph X Y m n once time (fun i => (steps i).stop)
    (fun i => ((steps i).initial _).trans (start i)) fun i => (steps i).span
  exact separated hd hp hs R.parallel short (fun i => (T i).a - 2 * U) U
    (fun j => (steps j).span.le) (fun i j _ => R.clearance i _ (mask j).1)
    fun i j axis => by rw [(steps j).initial]; exact (mask j).2 i axis

end SquarePacking.Deficiency.PhysicalWindows
