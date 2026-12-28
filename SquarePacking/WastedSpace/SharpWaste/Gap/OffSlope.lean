module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WindowDrift
public import SquarePacking.WastedSpace.SharpWaste.Gap.CleanBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A small full source on the low part of a sampled leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

def OffSlope (P : Packing (Fin n) L L) (δ σ p : ℝ) (Q : Set Point) :=
  ∀ z ∈ rect L L, z ∉ Q → high P .vertical p z = 0 →
    |capVelocity P.pinwheelCompletion δ z| ≤ 3 * σ

/-- Take the local waste threshold at the low scale. This allows
the same area test as for raw histories, with a larger bad set. -/
theorem off_slope :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ σ γ : ℝ} {P : Packing (Fin n) L L},
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ →
      ∃ Q, MeasurableSet Q ∧ volume Q ≤ ENNReal.ofReal (bitCost C (4 * σ) P.waste) ∧
        OffSlope P δ σ |γ| Q := by
  obtain ⟨C,pc,price⟩ := velocity_error
  refine ⟨C,pc,?_⟩
  intro n L δ σ γ P hl hp hs shape
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  obtain ⟨Q,mq,cq,get⟩ := bit_exceptions P hl pc (mul_pos (by norm_num : (0 : ℝ) < 4) shape.1)
  refine ⟨Q,mq,cq,?_⟩
  intro z hz clear zero
  obtain ⟨filled,_,small⟩ := get z clear
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, (P.tile i).openTile from
    Classical.byContradiction fun no => filled ⟨hz,no⟩)
  have low := (shape.2.2.2 i).resolve_right (by
    intro eq
    have rawEq : raw P.tile (TransportDirection.vertical.physical z) =
        (P.tile i).inclination := tileField_of_mem P.tile P.disjoint _ hi
    rw [high,rawEq,← UnitSquare.abs_signedAngle,eq,highBit,ite_eq_left rfl] at zero
    exact one_ne_zero zero)
  have near : |capVelocity P.pinwheelCompletion δ z - slopeWeight δ (P.tile i)| ≤
      C * wasteAt P.pinwheelCompletion z :=
    price _ (P.pinwheelCompletion_disjoint hl hl) hp cap (.inl i) z
      ((P.tile i).openTile_subset_closedTile hi)
  have slow := (slopeWeight_le_cap hp cap (P.tile i)).trans
    (mul_le_mul_of_nonneg_left ((min_le_left ..).trans low) (by norm_num))
  have h := (abs_sub_abs_le_abs_sub _ _).trans near
  linarith only [small,slow,h]

theorem PhaseAngles.full_size (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L)
    (hs : δ ≤ slopeCutoffAngle) (z : Point) :
    |phaseSource P γ δ z| ≤ 20 * |γ| ^ 2 := by
  have speed := shape.slow hl hs δ (.inl rfl) z
  apply (slope_size γ _).trans
  exact (mul_le_mul (add_le_add le_rfl speed) speed (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem PhaseAngles.off_size (shape : PhaseAngles P δ σ γ) {z : Point}
    (speed : |capVelocity P.pinwheelCompletion δ z| ≤ 3 * σ) :
    |phaseSource P γ δ z| ≤ 12 * |γ| * σ := by
  apply (slope_size γ _).trans
  have h : |γ| + |capVelocity P.pinwheelCompletion δ z| ≤ 4 * |γ| := by
    linarith only [speed,shape.2.1]
  exact (mul_le_mul h speed (abs_nonneg _) (by positivity)).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
