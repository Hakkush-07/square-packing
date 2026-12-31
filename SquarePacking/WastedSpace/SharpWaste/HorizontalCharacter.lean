module

public import SquarePacking.WastedSpace.SharpWaste.AffinePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal flatness in the moving frame

In section order (q,p) the rotation contributes the phase
x − p = x₀ + (cos β − 1)p − (sin β)q. Keep the full expression,
including its longitudinal term.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

/-- The original horizontal phase, with the background value on gaps and edges. -/
def horizontalCharacter (tile : ι → UnitSquare) (p : Point) : ℂ :=
  axialPhase (fun i => (tile i).canonical.swapAxes) p.swap

def horizontalOffset (frame : UnitSquare) (u : Point) : ℝ :=
  frame.center.1 + u.2 * (Real.cos frame.angle - 1) - u.1 * Real.sin frame.angle

theorem horizontalCharacter_eq (tile : ι → UnitSquare) (frame : UnitSquare) (p : Point) :
    let u := (frame.coord p).swap
    horizontalCharacter tile p = gridPhase (horizontalOffset frame u) *
      rotatedPhase tile frame .horizontal u := by
  intro u
  have off : horizontalOffset frame u = p.1 - u.2 := by
    have eq := congrArg Prod.fst (frame.verticalLine_coord p)
    simp only [UnitSquare.verticalLine] at eq
    simp only [horizontalOffset, u, Prod.fst_swap, Prod.snd_swap]
    linarith
  have eq (i) : tileForward (framedTile .horizontal frame (tile i)) u =
      tileForward (tile i).canonical.swapAxes p.swap := by
    have mem : u ∈ (framedTile .horizontal frame (tile i)).openTile ↔
        p.swap ∈ (tile i).canonical.swapAxes.openTile := by
      rw [UnitSquare.openTile_swapAxes, mem_preimage, Prod.swap_swap, UnitSquare.openTile_canonical]
      exact sectionCoord_mem .horizontal frame (tile i) p
    by_cases h : p.swap ∈ (tile i).canonical.swapAxes.openTile
    · rw [tileForward, tileForward, indicator_of_mem (mem.mpr h), indicator_of_mem h]
      simp only [framedTile, UnitSquare.coord_swapAxes, u, Prod.swap_swap, coord_relativeTile]
    · rw [tileForward, tileForward, indicator_of_notMem (mt mem.mp h), indicator_of_notMem h]
  simp only [horizontalCharacter, rotatedPhase, axialPhase, Function.comp_apply, eq, off,
    Prod.snd_swap, ← gridPhase_add, sub_add_sub_cancel]

theorem integrableOn_horizontal_distance
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (z : Point) (R : ℝ) (b : ℂ) :
    IntegrableOn (fun p => ‖horizontalCharacter tile p - b‖) (box z R) := by
  let frame : UnitSquare := ⟨z, 0⟩
  have mo : Continuous (fun p => horizontalOffset frame (frame.coord p).swap) := by
    have h := frame.continuous_coord
    unfold horizontalOffset
    fun_prop
  have mg := (measurable_rotatedPhase hd frame .horizontal).comp
    (measurable_swap.comp frame.continuous_coord.measurable)
  have mh : Measurable (horizontalCharacter tile) := by
    rw [show horizontalCharacter tile = _ from funext (horizontalCharacter_eq tile frame)]
    exact ((continuous_gridPhase.comp mo).measurable.mul mg)
  have one (p) : ‖horizontalCharacter tile p‖ = 1 := norm_axialPhase ..
  apply (integrableOn_const (C := 1 + ‖b‖) (compact_box _ _).measure_ne_top).mono'
    (mh.sub measurable_const).norm.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by rw [one])

/-- Pull back the entire rotated box before using physical flatness. -/
theorem horizontal_offset_of_integrable
    (frame : UnitSquare) (b : ℂ) {R r : ℝ} (sub : 2 * R ≤ r)
    (hi : IntegrableOn (fun p => ‖horizontalCharacter tile p - b‖) (box frame.center r)) :
    let F := rotatedPhase tile frame .horizontal
    (∫ u in box 0 R, ‖gridPhase (horizontalOffset frame u) * F u - b‖) ≤
      ∫ p in box frame.center r, ‖horizontalCharacter tile p - b‖ := by
  intro F
  let w := fun u => ‖gridPhase (horizontalOffset frame u) * F u - b‖
  have sw : (∫ u in box 0 R, w u.swap) = ∫ u in box 0 R, w u := by
    rw [restrict_centered_box]
    exact integral_prod_swap w
  have lift := frame.measurePreserving_coord.setIntegral_preimage_emb
    (frame.continuous_coord.measurable.measurableEmbedding frame.coord_injective)
    (fun u => w u.swap) (box 0 R)
  have eq : (fun p => w (frame.coord p).swap) = fun p => ‖horizontalCharacter tile p - b‖ := by
    funext p
    rw [horizontalCharacter_eq tile frame]
  have inside : frame.coord ⁻¹' box 0 R ⊆ box frame.center r := by
    intro p hp
    exact box_mono _ sub (sectionCoord_inside .vertical frame hp)
  change (∫ u in box 0 R, w u) ≤ _
  rw [← sw, ← lift, eq]
  exact setIntegral_mono_set hi
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall inside)

theorem horizontal_offset_integral
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (b : ℂ) {R r : ℝ} (sub : 2 * R ≤ r) :
    let F := rotatedPhase tile frame .horizontal
    (∫ u in box 0 R, ‖gridPhase (horizontalOffset frame u) * F u - b‖) ≤
      ∫ p in box frame.center r, ‖horizontalCharacter tile p - b‖ :=
  horizontal_offset_of_integrable frame b sub (integrableOn_horizontal_distance hd _ _ _)

end SquarePacking.WastedSpace.SharpWaste
