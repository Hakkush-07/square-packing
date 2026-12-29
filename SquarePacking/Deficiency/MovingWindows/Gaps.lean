module

public import SquarePacking.Deficiency.MovingWindows.Piece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One assignment of trimmed gaps for both axes

The contact keys on different slabs refer to the original packing.
An ordered pair determines its direction and, by separation, the
window and slab in that direction. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

theorem slab_bound {α : Type*} [Fintype α] {n : ℕ} {L δ τ ρ η κ : ℝ}
    (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work}
    {B : α → ℝ} {s : α → ℝ → ℝ} (dis : Parallel Q)
    (chosen : ∀ i, Selected (Q i) (R i) ρ η (B i))
    (fits : ∀ i, Fits (Q i) (R i) ρ κ (B i) (s i))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    {G : Family P.pinwheelCompletion η} (full : Complete (dis.windows R) G ρ) :
    (∑ i, slabSum (Q i) (R i) (s i)) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * P.waste) := by
  classical
  let β := Σ i, ↥(R i).kept
  have ex (b : β) : ∃ (D : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact _),
      D.t = b.2.val ∧
      D.variation = frozen (Q b.1).mean (s b.1) (Q b.1).M (Q b.1).floor b.2.val ∧
      Assigned (dis.windows R) P.pinwheelCompletion (Q b.1).d b.1 D K :=
    (chosen b.1).piece (P.pinwheelCompletion_disjoint hl hl) hp hs C (dis.region _) rfl
      (fits b.1) b.2.property
  choose D K time value fit using ex
  have once (i : β) (_ : i ∈ Finset.univ) (j : β) (_ : j ∈ Finset.univ)
      (_ : (Q i.1).d = (Q j.1).d) (e : i.1 = j.1) (t : (D i).t = (D j).t) : i = j := by
    rw [time, time] at t
    rcases i with ⟨i, x⟩
    rcases j with ⟨j, y⟩
    dsimp only at e t
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext t)
  have sep : Separated (dis.windows R) := fun _ i => (chosen i).slabs.separated
  obtain ⟨F, m, sl⟩ := assigned_family Finset.univ D K (fun i => (Q i.1).d) Sigma.fst
    sep once (fun i _ => fit i)
  have bound := finite_charge P hl (dis.windows R) F G sl full.smooth _ D m C δ full.long
  have eq : (∑ b, (D b).variation) = ∑ i, slabSum (Q i) (R i) (s i) := by
    simp_rw [value]
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort _
      (frozen (Q i).mean (s i) (Q i).M (Q i).floor)
  rwa [eq] at bound

end SquarePacking.Deficiency.MovingWindows
