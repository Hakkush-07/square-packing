module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnPhase
import Mathlib.Tactic.Linarith

/-! # Local area charges for the return along a vertical trajectory -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {n : ℕ} {L γ : ℝ} {P : Packing (Fin n) L L} {H : Finset (Fin n)}
    {D U : Set Point} {v : Point → ℝ}

def returnDensity (U B : Set Point) (γ : ℝ) (z : Point) :=
  U.indicator (fun _ => (2 : ℝ≥0∞)) z + B.indicator (fun _ => ENNReal.ofReal (9 * γ ^ 2)) z

theorem return_density {B : Set Point} (mu : MeasurableSet U) (mb : MeasurableSet B) (γ : ℝ) :
    Measurable (returnDensity U B γ) ∧
      (∫⁻ z, returnDensity U B γ z) = 2 * volume U + ENNReal.ofReal (9 * γ ^ 2) * volume B := by
  have m : Measurable (U.indicator (fun _ => (2 : ℝ≥0∞))) := measurable_const.indicator mu
  refine ⟨m.add (measurable_const.indicator mb),?_⟩
  unfold returnDensity
  rw [lintegral_add_left m,lintegral_indicator mu,lintegral_indicator mb,
    setLIntegral_const,setLIntegral_const]

theorem return_gap {z : Point} (inside : z ∈ rect L L)
    (buf : disk z 10 ∩ gaps P.pinwheelCompletion ⊆ U)
    (speed : |v z| ≤ 1 / 2)
    (miss : ∀ i, z ∉ (TransportDirection.vertical.sectionTile (P.tile i)).closedTile) :
    ENNReal.ofReal |1 + frameRate γ v z| ≤ returnDensity U (offHigh P.tile H D) γ z := by
  have hole : z ∈ U := by
    apply buf
    refine ⟨show z ∈ disk z 10 by simp [disk],?_⟩
    intro cov
    obtain ⟨i,hi⟩ := mem_iUnion.mp cov
    rcases i with i|i
    · apply miss i
      rw [TransportDirection.closedTile_sectionTile]
      exact (P.tile i).openTile_subset_closedTile hi
    exact disjoint_left.mp (i.1.openTile_disjoint_rect L L i.2) hi inside
  rw [returnDensity,indicator_of_mem hole]
  exact (ENNReal.ofReal_le_ofReal (frame_rate_hole speed γ)).trans (by simp)

theorem return_tile {z : Point} (inside : z ∈ D)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2)
    (speed : |v z| ≤ 4 * |γ|) (i : Fin n)
    (hit : z ∈ (TransportDirection.vertical.sectionTile (P.tile i)).openTile) :
    let θ := (TransportDirection.vertical.sectionTile (P.tile i)).angle
    ENNReal.ofReal |1 - cos θ - (-v z) * sin θ + frameRate γ v z| ≤
      returnDensity U (offHigh P.tile H D) γ z := by
  change ENNReal.ofReal |1 - cos (P.tile i).signedAngle -
    (-v z) * sin (P.tile i).signedAngle + frameRate γ v z| ≤ _
  by_cases hi : i ∈ H
  · rw [high i hi,frame_rate_high,abs_zero,ENNReal.ofReal_zero]
    exact bot_le
  have outside : z ∈ offHigh P.tile H D := by
    refine ⟨inside,?_⟩
    intro cov
    obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp cov
    rw [TransportDirection.openTile_sectionTile] at hit
    exact disjoint_left.mp (P.disjoint (show i ≠ j from fun eq => hi (eq ▸ hj))) hit hz
  have tilt : |(P.tile i).signedAngle| ≤ |γ| := by
    rw [UnitSquare.abs_signedAngle]
    linarith [low i hi,abs_nonneg γ]
  rw [returnDensity,indicator_of_mem outside]
  exact (ENNReal.ofReal_le_ofReal (frame_rate_low speed tilt)).trans le_add_self

end SquarePacking.WastedSpace.SharpWaste.Gap
