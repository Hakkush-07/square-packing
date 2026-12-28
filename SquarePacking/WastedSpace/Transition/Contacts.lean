module

public import SquarePacking.WastedSpace.Transition.Selection
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReservedCharge
import Mathlib.Tactic.Linarith

/-! # Keeping the actual contact payments through the common variation estimate -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging

/-- The unscaled physical charges, before the end and approximation errors.
All contacts have a positive width uniform in the board size. -/
structure Contacts {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (r : ℝ)
    (A : Set Point) (u : ℝ) where
  α : Type
  windows : Windows α
  η : ℝ
  v : ℝ
  pos : 0 < u
  long : u ≤ v
  D : Charging.Family P.pinwheelCompletion η
  G : Charging.Family P.pinwheelCompletion η
  slabs : ∀ j ∈ D.keys, ∃ i t, SlabUse windows P.pinwheelCompletion j i t
  smooth : ∀ j ∈ G.keys, SmoothUse windows P.pinwheelCompletion j
  widths : ∀ j ∈ D.keys, u ≤ D.width j
  lengths : ∀ j ∈ G.keys, v ≤ G.width j
  acrossSlabs : Transverse r A D
  acrossSmooth : Transverse r A G

variable {n : ℕ} {L r u η ρ κ τ : ℝ} {A : Set Point} {P : Packing (Fin n) L L}

def Contacts.amount (F : Contacts P r A u) (δ : ℝ) :=
  2 * F.D.total + F.v ^ 2 * F.G.jumps δ

theorem Contacts.bounds (F : Contacts P r A u) (hl : 0 ≤ L) (δ : ℝ) :
    F.amount δ ∈ Icc (0 : ℝ) (2 * P.waste) := by
  have a := F.D.nonneg (P.pinwheelCompletion_disjoint hl hl)
  have b : 0 ≤ F.G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨add_nonneg (by positivity) (by positivity),
    joint_charge P hl F.windows F.D F.G F.slabs F.smooth δ
      (F.pos.le.trans F.long) F.lengths⟩

theorem Contacts.toPayments {k : ℕ} {P : Packing (Fin n) (k + r) (k + r)}
    (F : Contacts P r A u) {δ E σ b : ℝ} (narrow : r ≤ σ * u)
    (le : b * E ≤ F.amount δ + σ * E) : Nonempty (Payments P A E σ b) :=
  ⟨⟨F.α,F.windows,F.η,δ,u,F.v,F.pos,F.long,narrow,F.D,F.G,F.slabs,F.smooth,
    F.widths,F.lengths,F.acrossSlabs,F.acrossSmooth,le⟩⟩

/-- A matching may contain unused keys. Remove them before imposing a
width bound. Every remaining key has the width of its assigned slot. -/
theorem wide_matching {β : Type} (S : Finset β) (D : β → Piece ℤ η ρ κ)
    (F : Charging.Family P.pinwheelCompletion η) (fit : Charging.Matched S D F) :
    ∃ H : Charging.Family P.pinwheelCompletion η,
      H.keys ⊆ F.keys ∧ Charging.Matched S D H ∧
      ∀ j ∈ H.keys, ρ - 4 * η ≤ H.width j := by
  classical
  let H : Charging.Family P.pinwheelCompletion η :=
    ⟨F.keys.filter (fun j => ρ - 4 * η ≤ F.width j), F.mid, F.width,
      fun j hj => F.valid j (Finset.mem_filter.mp hj).1⟩
  obtain ⟨K,once,assign⟩ := fit
  refine ⟨H,Finset.filter_subset ..,⟨K,once,?_⟩,fun j hj => (Finset.mem_filter.mp hj).2⟩
  intro x hx
  have a := assign x hx
  refine ⟨Finset.mem_filter.mpr ⟨a.1,?_⟩,a.2⟩
  rw [a.2.2.2.2,Piece.width]
  apply sub_le_sub_right
  split
  · exact (D x.1).left
  exact (D x.1).right

theorem matched_charges {α β : Type} (hl : 0 ≤ L) (W : Windows α)
    (F G : Charging.Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ F.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (S : Finset β) (D : β → Piece ℤ η ρ κ) (fit : Charging.Matched S D F)
    (acc : Charging.Accuracy τ ρ η κ) (δ : ℝ)
    (wide : ∀ j ∈ F.keys, ρ - 4 * η ≤ F.width j)
    (long : ∀ j ∈ G.keys, 1 - ρ - 4 * η ≤ G.width j)
    (f : Transverse r A F) (g : Transverse r A G) :
    ∃ H : Contacts P r A (ρ - 4 * η),
      (∑ i ∈ S, (D i).variation) + ENNReal.ofReal (G.jumps δ) ≤
        ENNReal.ofReal (H.amount δ + τ * P.waste) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨trim,sk,pu,half,loss,cf⟩ := acc.bounds
  have pt := acc.pos
  have pr := acc.split
  have pe := acc.trim
  have pk := acc.relative
  refine ⟨⟨α,W,η,1 - ρ - 4 * η,by linarith,by linarith [acc.narrow,acc.small],
    F,G,slabs,smooth,wide,long,f,g⟩,?_⟩
  have rem := joint_charge P hl W F G slabs smooth δ pu long
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have first := F.nonneg hd
  have b : F.total ≤ P.waste := by
    linarith only [rem,mul_nonneg (sq_nonneg (1 - ρ - 4 * η)) nj]
  have j : G.jumps δ ≤ 4 * P.waste := by
    linarith only [rem,first,mul_le_mul_of_nonneg_right half nj]
  have nf : 0 ≤ factor η ρ κ := by unfold factor; positivity
  have bound := (slab_sum S D pe.le pr trim pk sk).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (fit.total hd) nf))
  refine (add_le_add bound le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg nf first) nj]
  apply ENNReal.ofReal_le_ofReal
  change factor η ρ κ * F.total + G.jumps δ ≤
    2 * F.total + (1 - ρ - 4 * η) ^ 2 * G.jumps δ + τ * P.waste
  linarith only [mul_le_mul_of_nonneg_right cf first,mul_le_mul_of_nonneg_right loss nj,
    mul_le_mul_of_nonneg_left b pt.le,mul_le_mul_of_nonneg_left j pt.le]

end SquarePacking.WastedSpace.Transition
