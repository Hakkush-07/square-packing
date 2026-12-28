module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing diagonal errors without clipping tiles at the boundary

A test supported in the box may be integrated on the entire interiors
of the selected tiles. Its uncovered contribution is paid for separately.
Both angular moments are taken in the original physical coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

theorem sum_angleMoments_le
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {z : Point} {r e : ℝ} (he : 0 ≤ e) (s : Finset ι) (β : ℝ)
    (inside : ∀ i ∈ s, (tile i).closedTile ⊆ box z r) :
    (∑ i ∈ s, (e * |(tile i).signedAngle - β| + |(tile i).signedAngle - β| ^ 2)) ≤
      e * (∫ p in box z r, angleError tile β p) +
        ∫ p in box z r, angleError tile β p ^ 2 := by
  let U := ⋃ i ∈ s, (tile i).openTile
  have sub (i) (h : i ∈ s) : (tile i).openTile ⊆ box z r :=
    (tile i).openTile_subset_closedTile.trans (inside i h)
  have hu : U ⊆ box z r := iUnion₂_subset sub
  have hi := (integrableOn_angleError hd β z r).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left (sum_angleError_le hd s β inside) he)
  apply le_trans _ (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => @hu _))
  unfold U
  rw [integral_biUnion_finset s (fun i _ => (tile i).isOpen_openTile.measurableSet)
    (fun _ _ _ _ h => hd h) (fun i h => hi.mono_set (sub i h))]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  have eq : EqOn (fun p => angleError tile β p ^ 2)
      (fun _ => |(tile i).signedAngle - β| ^ 2) (tile i).openTile :=
    fun _ hp => congrArg (· ^ 2) (angleError_of_mem hd β hp)
  rw [setIntegral_congr_fun (tile i).isOpen_openTile.measurableSet eq, setIntegral_const,
    measureReal_def, (tile i).volume_openTile, ENNReal.toReal_one, one_smul]

/-- No term for the perimeter of the test box occurs in this decomposition. -/
theorem integral_tiles_and_gaps
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) {R : ℝ} (cover : ∀ p ∈ box 0 R, ∀ i, p ∈ (tile i).openTile → i ∈ s)
    {f : Point → ℂ} (hi : Integrable f) (out : ∀ p ∉ box 0 R, f p = 0) :
    (∫ p in box 0 R, f p) = (∑ i ∈ s, ∫ p in (tile i).openTile, f p) +
      ∫ p in box 0 R ∩ gaps tile, f p := by
  let U := ⋃ i ∈ s, (tile i).openTile
  let S := box 0 R ∩ gaps tile
  have hU : Disjoint U S := by
    apply disjoint_left.mpr
    intro p hp hs
    obtain ⟨i, _, mem⟩ := mem_iUnion₂.mp hp
    exact hs.2 (mem_iUnion.mpr ⟨i, mem⟩)
  have out' (p) (hp : p ∉ U ∪ S) : f p = 0 := by
    apply out
    intro h
    apply hp
    by_cases ht : ∃ i, p ∈ (tile i).openTile
    · obtain ⟨i, mem⟩ := ht
      exact Or.inl (mem_iUnion₂.mpr ⟨i, cover p h i mem, mem⟩)
    · exact Or.inr ⟨h, fun m => ht (mem_iUnion.mp m)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero out,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero out',
    setIntegral_union hU ((measurableSet_box _ _).inter (measurable_gaps _))
      hi.integrableOn hi.integrableOn]
  unfold U
  rw [integral_biUnion_finset s (fun i _ => (tile i).isOpen_openTile.measurableSet)
    (fun _ _ _ _ h => hd h) (fun _ _ => hi.integrableOn)]

end SquarePacking.WastedSpace.SharpWaste
