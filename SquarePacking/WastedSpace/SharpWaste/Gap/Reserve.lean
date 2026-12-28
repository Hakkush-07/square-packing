module

public import SquarePacking.WastedSpace.SharpWaste.Charging.JointCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local slack in the actual contact allocation
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {ι α : Type*} {tile : ι → UnitSquare} {η : ℝ}

/-- Distinct contact keys give disjoint payments, including payments for
opposite directions. This also applies to contacts in a discarded region. -/
theorem independent (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (F G : Charging.Family tile η) (keys : Disjoint F.keys G.keys) :
    Disjoint F.holes G.holes := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨k,hk,p⟩ := mem_iUnion₂.mp hz
  obtain ⟨j,hj,q⟩ := mem_iUnion₂.mp hz'
  have eq := Contact.unique hd ((F.valid k hk).hole hd p).1 ((G.valid j hj).hole hd q).1
  exact Finset.disjoint_left.mp keys hk (eq.symm ▸ hj)

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}

/-- Reserve any measurable part of the uncovered set. The other charges
are unchanged provided that their physical gaps miss the reserve. -/
theorem joint_with_reserve (hl : 0 ≤ L) (W : Windows α)
    (D G : Charging.Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ D.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (δ : ℝ) {u : ℝ} (pu : 0 ≤ u) (long : ∀ k ∈ G.keys, u ≤ G.width k)
    (A : Set Point) (ma : MeasurableSet A) (empty : A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ)
    (miss : Disjoint A (D.holes ∪ G.holes)) :
    2 * D.total + u ^ 2 * G.jumps δ + 2 * (volume A).toReal ≤ 2 * P.waste := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have dis : Disjoint D.holes G.holes := by
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨k,hk,pk⟩ := mem_iUnion₂.mp hp
    obtain ⟨j,hj,pj⟩ := mem_iUnion₂.mp hq
    obtain ⟨i,t,use⟩ := slabs k hk
    exact disjoint_left.mp (disjoint_charges hd (D.valid k hk) (G.valid j hj)
      use (smooth j hj)) pk pj
  obtain ⟨sub,vol⟩ := D.volume_eq hd
  obtain ⟨sub',vol'⟩ := G.volume_eq hd
  have bound := measure_mono (μ := volume) (union_subset (union_subset sub sub') empty)
  rw [measure_union miss.symm ma,measure_union dis G.measurable,vol,vol',
    P.volume_pinwheelCompletion_uncovered hl] at bound
  have fin : volume A ≠ ∞ :=
    ne_top_of_le_ne_top ((P.volume_pinwheelCompletion_uncovered hl).trans_ne
      ENNReal.ofReal_ne_top) (measure_mono empty)
  have d := D.nonneg hd
  have g := G.nonneg hd
  rw [← ENNReal.ofReal_add d g,← ENNReal.ofReal_toReal fin,
    ← ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (P.waste_nonneg hl hl)] at bound
  linarith only [bound,G.long_charge hd δ pu long]

/-- Integrated version of the square-over-waste estimate. The first
factor counts unweighted jumps, so short contacts need no lower width. -/
theorem contact_moment
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (F : Charging.Family tile η) (δ : ℝ) :
    (∑ k ∈ F.keys, F.width k * k.jump tile δ) ^ 2 ≤ F.jumps δ * (2 * F.total) := by
  unfold Charging.Family.jumps Charging.Family.total
  rw [Finset.mul_sum]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => abs_nonneg _)
    (fun k hk => mul_nonneg (by norm_num) ((F.valid k hk).nonneg hd)) ?_
  intro k hk
  have paid := (F.valid k hk).jump_le hd δ
  have nn : 0 ≤ k.jump tile δ := abs_nonneg _
  linarith only [mul_le_mul_of_nonneg_left paid nn]

/-- Unused contacts of one normal may be placed alongside the retained
slabs and smooth contacts. Their jumps at any width are paid out of the
slack. No probabilistic choice of the unused contacts is required. -/
theorem unused_contacts (hl : 0 ≤ L) (W : Windows α)
    (D G F : Charging.Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ D.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (δ : ℝ) {u : ℝ} (pu : 0 ≤ u) (long : ∀ k ∈ G.keys, u ≤ G.width k)
    (outD : Disjoint F.keys D.keys) (outG : Disjoint F.keys G.keys) :
    (∑ k ∈ F.keys, F.width k * k.jump P.pinwheelCompletion δ) ^ 2 ≤
      F.jumps δ * (2 * P.waste - (2 * D.total + u ^ 2 * G.jumps δ)) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨sub,vol⟩ := F.volume_eq hd
  have miss := disjoint_union_right.mpr ⟨independent hd F D outD,independent hd F G outG⟩
  have bound := joint_with_reserve hl W D G slabs smooth δ pu long F.holes F.measurable sub miss
  rw [vol,ENNReal.toReal_ofReal (F.nonneg hd)] at bound
  have nn : 0 ≤ F.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (contact_moment hd F δ).trans (mul_le_mul_of_nonneg_left (by linarith only [bound]) nn)

end SquarePacking.WastedSpace.SharpWaste.Gap
