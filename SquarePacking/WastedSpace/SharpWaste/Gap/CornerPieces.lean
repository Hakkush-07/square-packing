module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CleanFrame
import Mathlib.Tactic.Ring

/-! # The four remaining terms of the clipped high tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

def xPhase (Q : UnitSquare) := gridPhase (foot Q).1
def yPhase (Q : UnitSquare) := gridPhase (foot Q).2

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b j k : ℝ}
    {p r s t : ι}

private theorem corner_term (f : CleanFrame q H a b j k) {x y : ℝ}
    (hp : p ∈ H) (atP : (x, y) ∈ (q p).openTile) :
    (∑ i ∈ H, chordEnd (foot (q i)).1 x * chordEnd (foot (q i)).2 y) =
      (gridPhase x - xPhase (q p)) * (gridPhase y - yPhase (q p)) := by
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [f.box hp] at atP
    exact congrArg₂ (· * ·) (indicator_of_mem atP.1 _) (indicator_of_mem atP.2 _)
  intro i hi ne
  have out := disjoint_left.mp (f.dis ne.symm) atP
  rw [f.box hi,mem_prod] at out
  unfold chordEnd
  by_cases h : x ∈ Ioo (foot (q i)).1 ((foot (q i)).1 + 1)
  · rw [indicator_of_notMem (show y ∉ Ioo (foot (q i)).2 ((foot (q i)).2 + 1) from
      fun e => out ⟨h,e⟩),mul_zero]
  rw [indicator_of_notMem h,zero_mul]

/-- Endpoints on both axes give four corner contributions. This does
not require that the four corners lie in different tiles. -/
theorem CleanFrame.high_moment (f : CleanFrame q H a b j k)
    (hp : p ∈ H) (hr : r ∈ H) (hs : s ∈ H) (ht : t ∈ H)
    (bl : (a, j) ∈ (q p).openTile) (br : (b, j) ∈ (q r).openTile)
    (tl : (a, k) ∈ (q s).openTile) (tr : (b, k) ∈ (q t).openTile) :
    (∑ i ∈ H, moment ((Icc a b ×ˢ Icc j k) ∩ (q i).openTile)) =
      corners (gridPhase a) (gridPhase b) (gridPhase j) (gridPhase k)
        (xPhase (q p)) (xPhase (q r)) (xPhase (q s)) (xPhase (q t))
        (yPhase (q p)) (yPhase (q s)) (yPhase (q r)) (yPhase (q t)) := by
  let X := fun i => chordEnd (foot (q i)).1
  let Y := fun i => chordEnd (foot (q i)).2
  have eq (i) (hi : i ∈ H) :
      moment ((Icc a b ×ˢ Icc j k) ∩ (q i).openTile) =
        X i a * Y i j - X i b * Y i j - X i a * Y i k + X i b * Y i k := by
    rw [f.box hi,clipped_box _ _ f.ab f.jk]
    unfold X Y
    ring
  rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  unfold X Y
  rw [corner_term f hp bl,corner_term f hr br,corner_term f hs tl,corner_term f ht tr]
  rfl

/-- The area term is exactly the uncovered part of the rectangle. Only
the low tiles meeting it occur in the sum over whole tiles. -/
theorem CleanFrame.partition [Fintype ι] (f : CleanFrame q H a b j k) :
    let Q := Icc a b ×ˢ Icc j k
    moment Q = moment (frameHoles q Q) +
      (∑ i ∈ lowTiles q H Q, moment (q i).openTile) +
      ∑ i ∈ H, moment (Q ∩ (q i).openTile) := by
  classical
  intro Q
  have cq : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let part := fun i => Q ∩ (q i).openTile
  have split := moment_partition Finset.univ part Q cq
    (fun i _ => cq.measurableSet.inter (q i).isOpen_openTile.measurableSet)
    (fun _ _ => inter_subset_left)
    (fun _ _ _ _ ne => (f.dis ne).mono inter_subset_right inter_subset_right)
  have holes : (Q \ ⋃ i ∈ (Finset.univ : Finset ι), part i) = frameHoles q Q := by
    ext z
    simp only [part,frameHoles,Set.mem_sdiff,mem_iUnion,mem_inter_iff,Finset.mem_univ]
    aesop
  have rem : (∑ i ∈ Finset.univ \ H, moment (part i)) =
      ∑ i ∈ lowTiles q H Q, moment (q i).openTile := by
    have eq : lowTiles q H Q =
        (Finset.univ \ H).filter (fun i => (part i).Nonempty) := by
      ext i
      simp [lowTiles,part]
    rw [eq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split
    next hit =>
      rw [show part i = (q i).openTile from
        inter_eq_self_of_subset_right (f.whole (Finset.mem_sdiff.mp hi).2 hit)]
    next miss =>
      rw [not_nonempty_iff_eq_empty.mp miss]
      simp [moment]
  rw [holes,← Finset.sum_sdiff (Finset.subset_univ H),rem,← add_assoc] at split
  exact split

end SquarePacking.WastedSpace.SharpWaste.Gap
