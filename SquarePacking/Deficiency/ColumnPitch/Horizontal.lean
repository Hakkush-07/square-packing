module

public import SquarePacking.Deficiency.ColumnPitch.Alignment
public import SquarePacking.WastedSpace.UniformWaste
import SquarePacking.Geometry.ContactChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal alignment from the phase on whole tiles

Assign each tile to the unit column containing its center before using
any phase estimate. A width-three rectangle contains all the tiles of
the column. Its integral pays for the sum of their individual errors. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover WastedSpace.SharpWaste

variable {k n j : ℕ} {P : Packing (Fin n) k k} {p : Point} {i : Fin n} {l u : ℝ}

def index (P : Packing (Fin n) k k) (i : Fin n) := ⌊(P.tile i).center.1⌋₊

theorem index_lt (P : Packing (Fin n) k k) (i : Fin n) : index P i < k := by
  have h := (P.openTile_subset i (P.tile i).center_mem_openTile).1
  exact_mod_cast (Nat.floor_le h.1.le).trans_lt h.2

private theorem distance_eq (P : Packing (Fin n) k k) (i : Fin n) :
    |(P.tile i).center.1 - (index P i + 1 / 2 : ℝ)| =
      integerDistance ((P.tile i).center.1 - 1 / 2) := by
  have h := (P.openTile_subset i (P.tile i).center_mem_openTile).1
  have eq : round ((P.tile i).center.1 - 1 / 2) = (index P i : ℤ) := by
    rw [round_eq_iff]
    push_cast
    exact ⟨by linarith only [show (index P i : ℝ) ≤ (P.tile i).center.1 from Nat.floor_le h.1.le],
      by linarith only [show (P.tile i).center.1 < index P i + (1 : ℝ) from Nat.lt_floor_add_one _]⟩
  rw [integerDistance, eq, Int.cast_natCast]
  congr 1
  ring

def defect (P : Packing (Fin n) k k) (p : Point) :=
  ‖character P.pinwheelCompletion .horizontal p - 1‖ +
    2 * P.weightDensity (fun i => (P.tile i).inclination) p

theorem defect_nn (P : Packing (Fin n) k k) (p : Point) : 0 ≤ defect P p := by
  unfold defect
  refine add_nonneg (norm_nonneg _) (mul_nonneg zero_le_two ?_)
  by_cases h : ∃ i, p ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := h
    rw [P.weightDensity_of_mem _ hi]
    exact (P.tile i).inclination_nonneg
  rw [P.weightDensity_of_outside _ (not_exists.mp h)]

theorem defect_integrable (P : Packing (Fin n) k k) {T : Set Point} (fin : volume T ≠ ∞) :
    IntegrableOn (defect P) T := by
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have f : IntegrableOn (fun p => ‖character P.pinwheelCompletion .horizontal p - 1‖) T := by
    refine (integrableOn_const (C := (2 : ℝ)) fin).mono'
      (((measurable_character hd _).sub measurable_const).norm.aestronglyMeasurable) ?_
    apply ae_of_all
    intro p
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    apply (norm_sub_le ..).trans
    rw [norm_character, norm_one]
    norm_num
  exact f.add (((P.integrable_weightDensity
    (fun i => (P.tile i).inclination)).const_mul 2).integrableOn)

theorem tile_defect (hp : p ∈ (P.tile i).openTile) :
    |(P.tile i).center.1 - (index P i + 1 / 2 : ℝ)| + (P.tile i).inclination ≤ defect P p := by
  let d := TransportDirection.horizontal
  let q := d.sectionTile (P.tile i)
  let z := d.physical.symm p
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have mem : z ∈ q.openTile := by
    simpa only [q, z, d.openTile_sectionTile, mem_preimage, d.physical.apply_symm_apply] using hp
  have phase : character P.pinwheelCompletion d p = gridPhase (q.verticalLift z) :=
    axialPhase_interior (sections_disjoint hd d) (i := .inl i) mem
  have close := (q.abs_verticalLift_sub_center_le_angle
    (q.openTile_subset_closedTile mem)).trans_eq (d.abs_sectionTile_angle _)
  change |q.verticalLift z - ((P.tile i).center.1 - 1 / 2)| ≤ _ at close
  have bound := (boundaryPhaseDefect_bounds (q.verticalLift z)).1
  rw [boundaryPhaseDefect] at bound
  have near := (integerDistance_le ((P.tile i).center.1 - 1 / 2)
    (round (q.verticalLift z))).trans (abs_sub_le _ (q.verticalLift z) _)
  rw [abs_sub_comm _ (q.verticalLift z)] at near
  change _ ≤ (|(q.verticalLift z) - _| + integerDistance (q.verticalLift z)) at near
  rw [distance_eq, defect, phase, P.weightDensity_of_mem _ hp]
  linarith only [bound, near, close, norm_nonneg (gridPhase (q.verticalLift z) - 1)]

def zone (l u : ℝ) (j : ℕ) :=
  Icc ((j : ℝ) - 1) (j + 2 : ℝ) ×ˢ buffer l u

theorem zone_contains (hi : i ∈ group P l u (index P) j) : (P.tile i).openTile ⊆ zone l u j := by
  intro p hp
  obtain ⟨⟨lo, up⟩, rfl⟩ := (Finset.mem_filter.mp hi).2
  have inboard := (P.openTile_subset i (P.tile i).center_mem_openTile).1.1
  have a : (index P i : ℝ) ≤ (P.tile i).center.1 := Nat.floor_le inboard.le
  have b : (P.tile i).center.1 < index P i + (1 : ℝ) := Nat.lt_floor_add_one _
  obtain ⟨c, d⟩ := abs_lt.mp (center_bounds hp).1
  obtain ⟨e, f⟩ := abs_lt.mp (center_bounds hp).2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end SquarePacking.Deficiency.ColumnPitch
