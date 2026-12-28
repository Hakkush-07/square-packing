module

public import SquarePacking.WastedSpace.SharpWaste.Spans.AllSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The price of restricting the orientation set
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Charging Filter

/-- Count tile indices, so repeated representatives of one orientation
never count more than once. -/
def outsideSet {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (S : Finset Real.Angle) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => orientation (P.tile i).angle ∉ S

def orientationCount {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (θ : Real.Angle) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => orientation (P.tile i).angle = θ).card

/-- Deleting all tiles whose orientation is outside S costs exactly
one unit of waste per deletion. -/
theorem deletion {n j : ℕ} {L : ℝ} (hl : 0 ≤ L) (P : Packing (Fin n) L L)
    (S : Finset Real.Angle) (size : S.card ≤ j) :
    orientationWaste j L ≤ P.waste + (outsideSet P S).card := by
  classical
  let A := Finset.univ.filter fun i => orientation (P.tile i).angle ∈ S
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let Q : Packing (Fin A.card) L L := {
    tile := fun i => P.tile (e i)
    contained := fun i => P.contained (e i)
    disjoint := fun i k h => P.disjoint (show (e i).val ≠ (e k).val from
      fun eq => h (e.injective (Subtype.ext eq))) }
  have use : Q.UsesAtMost j := ⟨S,size,fun i => (Finset.mem_filter.mp (e i).property).2⟩
  have split : A.card + (outsideSet P S).card = n := by
    unfold A outsideSet
    rw [Finset.card_filter_add_card_filter_not]
    simp
  refine (orientationWaste_le hl Q use).trans_eq ?_
  simp only [Packing.waste,Fintype.card_fin]
  have eq : (A.card : ℝ) + (outsideSet P S).card = n := by exact_mod_cast split
  linarith

/-- The same estimate for every member of a prescribed set of four
directions, even if the packing does not use all four. -/
theorem delete_one {n : ℕ} {L : ℝ} (hl : 0 ≤ L) (P : Packing (Fin n) L L)
    (S : Finset Real.Angle) (size : S.card ≤ 4)
    (cover : ∀ i, orientation (P.tile i).angle ∈ S) {θ : Real.Angle} (mem : θ ∈ S) :
    orientationWaste 3 L ≤ P.waste + orientationCount P θ := by
  classical
  have h : (S.erase θ).card ≤ 3 := by rw [Finset.card_erase_of_mem mem]; omega
  refine (deletion hl P _ h).trans_eq ?_
  have eq : outsideSet P (S.erase θ) =
      Finset.univ.filter fun i => orientation (P.tile i).angle = θ := by
    ext i
    simp [outsideSet,cover i]
  rw [eq]
  rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
