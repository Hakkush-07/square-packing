module

public import SquarePacking.WastedSpace.SharpWaste.Charging.LineBound
public import SquarePacking.Geometry.PackingLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the exceptional lateral strips by separation

Only tiles meeting the small neighborhood are used, and the
total width is bounded independently of the packing and windows.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ} {G : Family tile η}
    {α : Type*} {W : Windows α} {z : α}

def patchCount : ℝ := (diskArea (1 + 1 + 1)).toReal

theorem patchCount_nn : 0 ≤ patchCount := ENNReal.toReal_nonneg

theorem touch.near (hi : touch tile d p x i) (hx : x ∈ side p.1) :
    (disk (d.physical p) 1 ∩ (tile i).closedTile).Nonempty := by
  obtain ⟨y,h,m⟩ := hi
  exact ⟨_,side_near hx (show y ∈ side p.2 from
    ⟨by linarith [abs_le.mp h],by linarith [abs_le.mp h]⟩) d,
    (tile i).openTile_subset_closedTile m⟩

theorem lateral_of_tilt {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (tilt : ∀ x ∈ side p.1, ∀ i, touch tile d p x i → (tile i).inclination ≤ η / 64)
    (ne : 0 ≤ e) :
    ∃ U : ℝ → ℝ, IntegrableOn U (side p.1) ∧ (∀ x, 0 ≤ U x) ∧
      (∫ x in side p.1, U x) ≤ patchCount * (4 * ρ * e) ∧
      ∀ x ∈ side p.1, e ≤ U x ∨ ∀ i, touch tile d p x i →
        |x - transverse tile d 1 i| ≤ 1 / 2 - ρ := by
  obtain ⟨A,size,mem,_⟩ := exists_finset_disk_cover tile hd (d.physical p) 1
  have bound : (A.card : ℝ) ≤ patchCount := by
    simpa [patchCount] using ENNReal.toReal_mono (diskArea_ne_top _) size
  let X := transverse tile d 1
  let f (i : ι) (x : ℝ) := spill (X i - 1 / 2) ρ e x + spill (X i + 1 / 2) ρ e x
  have nn (i x) : 0 ≤ f i x := add_nonneg (spill_nn ne ..) (spill_nn ne ..)
  have r := C.split
  have sp (c : ℝ) := spill_cost ne r.le c (side p.1)
  have int (i) (_ : i ∈ A) : IntegrableOn (f i) (side p.1) :=
    ((sp _).1.add (sp _).1).integrableOn
  refine ⟨fun x => ∑ i ∈ A, f i x, integrable_finsetSum _ int,
    fun x => Finset.sum_nonneg fun i _ => nn i x, ?_, ?_⟩
  · rw [integral_finsetSum _ int]
    apply le_trans (b := ∑ _i ∈ A, 4 * ρ * e)
    · apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [integral_add (sp _).1.integrableOn (sp _).1.integrableOn]
      linarith only [(sp (X i - 1 / 2)).2,(sp (X i + 1 / 2)).2]
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  intro x hx
  by_cases h : ∀ i, touch tile d p x i → |x - X i| ≤ 1 / 2 - ρ
  · exact Or.inr h
  push Not at h
  obtain ⟨i,hi,bad⟩ := h
  obtain ⟨q,hq,hc⟩ := hi.near hx
  have inA : i ∈ A := (mem i).mpr
    (mem_disk_comm.mp ((tile i).disk_subset_center_disk hc 1 (mem_disk_comm.mp hq)))
  obtain ⟨y,hy,m⟩ := hi
  have lo : |x - X i| ≤ 1 / 2 + η / 64 := (extent (tilt _ hx _ ⟨y,hy,m⟩) m).1
  left
  apply le_trans _ (Finset.single_le_sum (f := fun i => f i x) (fun i _ => nn i x) inA)
  unfold f
  rcases lt_abs.mp bad with b | b
  · apply le_trans _ (le_add_of_nonneg_left (spill_nn ne ..))
    rw [spill,indicator_of_mem]
    constructor <;> linarith [abs_le.mp lo,C.bounds.1,C.trim]
  apply le_trans _ (le_add_of_nonneg_right (spill_nn ne ..))
  rw [spill,indicator_of_mem]
  constructor <;> linarith [abs_le.mp lo,C.bounds.1,C.trim]

theorem lateral {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (S : Active W tile d p ρ η) (ne : 0 ≤ e) :
    ∃ U : ℝ → ℝ, IntegrableOn U (side p.1) ∧ (∀ x, 0 ≤ U x) ∧
      (∫ x in side p.1, U x) ≤ patchCount * (4 * ρ * e) ∧
      ∀ x ∈ side p.1, e ≤ U x ∨ ∀ i, touch tile d p x i →
        |x - transverse tile d 1 i| ≤ 1 / 2 - ρ := by
  exact lateral_of_tilt C hd S.tilt ne

theorem local_oscillation :
    ∃ A > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ (d : TransportDirection) (p : Point),
      ∀ x ∈ side p.1, ∀ i, touch tile d p x i → ∀ j, touch tile d p x j →
        |signedCap δ (tile j) - signedCap δ (tile i)| ≤ A * wasteAt tile (d.physical p) := by
  obtain ⟨A,ha,loc⟩ := exists_orientationDist_le_localWaste.{0}
  refine ⟨9 * A,by positivity,?_⟩
  intro ι tile hd δ hp hs d p x hx i hi j hj
  have close {k} (h : touch tile d p x k) :
      (disk (d.physical p) 4 ∩ (tile k).closedTile).Nonempty :=
    (h.near hx).mono (inter_subset_inter (disk_mono _ (by norm_num)) (Subset.rfl))
  rw [mul_assoc]
  exact (cap_components_le hp hs _ _).1.trans
    (mul_le_mul_of_nonneg_left (loc ι tile hd _ j i (close hj) (close hi)) (by norm_num))

end SquarePacking.WastedSpace.SharpWaste.Charging
