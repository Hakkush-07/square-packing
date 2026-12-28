module

public import SquarePacking.WastedSpace.SharpWaste.Charging.ResetSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two jumps of every comparison window

The end times here are the adjusted working ends. An injection
records which occurrence of a stopped or newborn piece owns each
internal end. Both directions share the total restart cost.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def Work.edge (R : Work) (side : Bool) := if side then R.first else R.last

def Tube.jump {ι : Type*} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : Tube tile δ) (R : Work) (side : Bool) :=
  ENNReal.ofReal (|Q.value R (R.edge side)| * Q.width (R.edge side))

variable {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    {L δ ρ η κ τ m ε T e K N C E : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {long : α → Bool}

def internal (long : α → Bool) (R : α → Work) (L : ℝ) :=
  Finset.univ.filter fun z : α × Bool =>
    long z.1 = false ∧ -2 < (R z.1).edge z.2 ∧ (R z.1).edge z.2 < L + 2

def AssignedEnds (long : α → Bool) (Q : α → Tube P.pinwheelCompletion δ)
    (R : α → Work) (Y : β → Batch e N) :=
  ∃ slot : ↥(internal long R L) ↪ (j : β) × (Y j).Slot,
    ∀ z, (Q z.val.1).width ((R z.val.1).edge z.val.2) ≤
      (Y (slot z).1).span (slot z).2

theorem end_charges (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (hk : 0 ≤ K) (he : 0 < e) (hn : 0 < N)
    (short : ∀ i, long i = false → (Q i).transform =
      compareAt (2 * K * e) (Q i).slope ((Q i).floor / (Q i).M))
    (Y : β → Batch e N) (cost : (∑ j, (Y j).cost) ≤ C)
    (ends : AssignedEnds long Q R Y) :
    (∑ i, if long i then 0 else ∑ b, (Q i).jump (R i) b) ≤ ENNReal.ofReal (25 * K * C / N) := by
  classical
  let pay (z : α × Bool) := if long z.1 then 0 else (Q z.1).jump (R z.1) z.2
  let S := internal long R L
  have eq : (∑ i, if long i then 0 else ∑ b, (Q i).jump (R i) b) =
      ∑ z : ↥S, pay z.val := by
    change _ = ∑ z ∈ S.attach, pay z.val
    rw [Finset.sum_attach S pay]
    have sub : (∑ z ∈ S, pay z) = ∑ z, pay z := by
      apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨i,b⟩ _ out
      cases g : long i with
      | true => simp [pay,g]
      | false =>
        have o : (R i).edge b ≤ -2 ∨ L + 2 ≤ (R i).edge b := by
          by_contra! h
          exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,h⟩)
        have zero := Tube.exterior_comparison (R := R i) hl hp hs
          (by positivity) (short i g) o
        simp [pay,g,Tube.jump,zero]
    rw [sub,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    cases g : long i <;> simp [pay,g]
  rw [eq]
  obtain ⟨slot,le⟩ := ends
  apply reset_slots Y cost hk he hn _ slot
  rintro ⟨⟨i,b⟩,mem⟩
  have g : long i = false := (Finset.mem_filter.mp mem).2.1
  obtain ⟨_,_,r⟩ := ready i
  have side : (R i).edge b ∈ Icc (Q i).l (Q i).r := by
    cases b <;> simp only [Work.edge, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      constructor <;> linarith [r.start,r.stop,r.timeOrder]
  have width : 0 ≤ (Q i).width ((R i).edge b) :=
    (show (0 : ℝ) ≤ 12 by norm_num).trans (r.wide.trans (r.room _ side))
  simp only [pay,g,Bool.false_eq_true,↓reduceIte,Tube.jump,Tube.value_comparison (short i g)]
  apply ENNReal.ofReal_le_ofReal
  have cap := comparison_cap (show 0 ≤ 2 * K * e by positivity) (Q i).slope
    ((Q i).floor / (Q i).M) (patched (R i).centers (Q i).discrepancy ((R i).edge b))
  exact mul_le_mul ((abs_of_nonneg cap.1).trans_le cap.2) (le ⟨(i,b),mem⟩) width (by positivity)

end SquarePacking.WastedSpace.SharpWaste.Charging
