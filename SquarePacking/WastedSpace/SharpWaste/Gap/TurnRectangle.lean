module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HighFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rectangle areas and tile phases in board coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {ι : Type*} {γ a b l u : ℝ}

def turned (γ : ℝ) (tile : ι → UnitSquare) := relativeTile (highFrame γ) ∘ tile

def region (γ a b l u : ℝ) := (highFrame γ).coord ⁻¹' (Icc a b ×ˢ Icc l u)

theorem region_measurable (γ a b l u : ℝ) : MeasurableSet (region γ a b l u) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage (highFrame γ).continuous_coord.measurable

theorem region_volume (γ a b l u : ℝ) :
    volume (region γ a b l u) = volume (Icc a b ×ˢ Icc l u) :=
  (highFrame γ).measurePreserving_coord.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet

theorem region_finite (γ a b l u : ℝ) : volume (region γ a b l u) ≠ ∞ := by
  rw [region_volume]
  exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top

theorem unturn_mem {tile : ι → UnitSquare} {i : ι} {z : Point} :
    unturn γ z ∈ (tile i).openTile ↔ z ∈ (turned γ tile i).openTile := by
  have h : (highFrame γ).coord (unturn γ z) ∈ (relativeTile (highFrame γ) (tile i)).openTile ↔
      unturn γ z ∈ (tile i).openTile :=
    sectionCoord_mem .vertical (highFrame γ) (tile i) (unturn γ z)
  rw [coord_unturn] at h
  exact h.symm

theorem unturn_region (γ a b l u : ℝ) :
    unturn γ ⁻¹' region γ a b l u = Icc a b ×ˢ Icc l u := by
  ext z
  simp only [region,mem_preimage,coord_unturn]

theorem padded_area (tile : ι → UnitSquare) (γ a b l u : ℝ) :
    volume (paddedHoles (turned γ tile) a b l u) =
      volume (frameHoles tile (region γ (a - 10) (b + 10) (l - 10) (u + 10))) := by
  rw [← unturn_volume γ (frameHoles ..)]
  unfold frameHoles
  rw [preimage_sdiff,unturn_region]
  congr 1
  ext z
  simp only [paddedHoles,frameHoles,mem_sdiff,mem_preimage,mem_iUnion,unturn_mem]

def offHigh (tile : ι → UnitSquare) (H : Finset ι) (Q : Set Point) :=
  Q \ ⋃ i ∈ H, (tile i).openTile

theorem offHigh_measurable (tile : ι → UnitSquare) (H : Finset ι) {Q : Set Point}
    (mq : MeasurableSet Q) : MeasurableSet (offHigh tile H Q) :=
  mq.diff (isOpen_iUnion (fun i => isOpen_iUnion fun _ => (tile i).isOpen_openTile)).measurableSet

/-- The relative vertical phase is exactly the error against the
affine phase in board coordinates, with no error from the rotation. -/
theorem region_error (tile : ι → UnitSquare) (γ a b l u : ℝ) (w : ℂ) :
    (∫ z in region γ a b l u, affineError tile (highFrame γ) w z) =
      ∫ z in Icc a b ×ˢ Icc l u, ‖axialPhase (turned γ tile) z - w‖ := by
  simp_rw [affineError_eq]
  let F := highFrame γ
  exact F.measurePreserving_coord.setIntegral_preimage_emb
    (F.continuous_coord.measurable.measurableEmbedding F.coord_injective)
    (fun z => ‖axialPhase (turned γ tile) z - w‖) _

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}

/-- Horizontal flatness is tested on the completed board. On an
occupied high tile its phase uses the original horizontal coordinate. -/
theorem physical_horizontal (hl : 0 ≤ L) {i : Fin n} (hi : (P.tile i).signedAngle = γ)
    {x y : ℝ} (hit : (x, y) ∈ (turned γ P.tile i).openTile) :
    horizontalCharacter P.pinwheelCompletion (unturn γ (x, y)) =
      horizontalPhase (cos γ) (sin γ) x y (turned γ P.tile i) := by
  let z := unturn γ (x, y)
  have mem : z ∈ (P.tile i).openTile := unturn_mem.mpr hit
  have sw : z.swap ∈ (P.tile i).canonical.swapAxes.openTile := by
    rw [UnitSquare.openTile_swapAxes,mem_preimage,Prod.swap_swap,UnitSquare.openTile_canonical]
    exact mem
  have eq := axialPhase_interior (sections_disjoint (P.pinwheelCompletion_disjoint hl hl)
    .horizontal) (i := .inl i) (p := z.swap) sw
  change horizontalCharacter P.pinwheelCompletion z = (P.tile i).canonical.swapAxes.verticalPhase
    z.swap at eq
  have coord := coord_relativeTile (highFrame γ) (P.tile i) z
  rw [show (highFrame γ).coord z = (x, y) from coord_unturn ..] at coord
  rw [eq,UnitSquare.verticalPhase,UnitSquare.verticalLift,UnitSquare.coord_swapAxes,Prod.swap_swap,
    ← coord,horizontalPhase]
  simp only [turned,Function.comp_apply,foot,Prod.snd_swap,UnitSquare.coord,relativeTile,
    hi,highFrame,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero,z,unturn,
    UnitSquare.verticalLine,Prod.fst_zero,zero_add]
  congr 1
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
