module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnSections
public import SquarePacking.WastedSpace.SharpWaste.Gap.AngleFee
public import SquarePacking.WastedSpace.SharpWaste.WindowResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact cancellation in a high tile along any vertical flow -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real ThreeAngles

variable {n : ℕ} {L γ δ : ℝ} {P : Packing (Fin n) L L} {H : Finset (Fin n)}

def returnVelocity (P : Packing (Fin n) L L) (δ : ℝ) :=
  TransportDirection.vertical.sectionVelocity (capVelocity P.pinwheelCompletion δ)

/-- Negative derivative of the phase added by the coordinate change. -/
def frameRate (γ : ℝ) (v : Point → ℝ) (z : Point) :=
  -(sin γ * v z + (1 - cos γ))

theorem return_speed (hl : 0 ≤ L) (pos : 0 < |γ|) (cap : |γ| ≤ δ) (hs : δ ≤ π / 8)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) (z : Point) :
    |returnVelocity P δ z| ≤ 4 * |γ| := by
  have single : SingleHigh P.pinwheelCompletion δ (|γ| / 2) |γ| := by
    refine ⟨cap,by linarith,?_⟩
    rintro (i|i)
    · by_cases hi : i ∈ H
      · right
        change (P.tile i).inclination = _
        rw [← UnitSquare.abs_signedAngle,high i hi]
      exact .inl (low i hi)
    left
    change (i.1.cell L L i.2).inclination ≤ _
    rw [show (i.1.cell L L i.2).inclination = 0 from
      gridSquare_inclination (i.1.gridIndex i.2)]
    exact (half_pos pos).le
  exact single_velocity hl (pos.trans_le cap) hs pos single .vertical z

theorem frame_rate_high (γ : ℝ) (v : Point → ℝ) (z : Point) :
    1 - cos γ - (-v z) * sin γ + frameRate γ v z = 0 := by unfold frameRate; ring

theorem frame_rate_low {v : Point → ℝ} {z : Point} {θ : ℝ}
    (speed : |v z| ≤ 4 * |γ|) (tilt : |θ| ≤ |γ|) :
    |1 - cos θ - (-v z) * sin θ + frameRate γ v z| ≤ 9 * γ ^ 2 := by
  have one (a : ℝ) (small : |a| ≤ |γ|) :
      |1 - cos a + v z * sin a| ≤ γ ^ 2 / 2 + 4 * γ ^ 2 := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one a)),abs_mul]
    apply add_le_add
    · have sq := pow_le_pow_left₀ (abs_nonneg _) small 2
      rw [sq_abs,sq_abs] at sq
      linarith [one_sub_sq_div_two_le_cos (x := a)]
    exact (mul_le_mul speed (abs_sin_le_abs.trans small) (abs_nonneg _)
      (by positivity)).trans_eq (by rw [mul_assoc,← sq,sq_abs])
  rw [show 1 - cos θ - (-v z) * sin θ + frameRate γ v z =
    (1 - cos θ + v z * sin θ) - (1 - cos γ + v z * sin γ) by unfold frameRate; ring]
  exact (abs_sub ..).trans ((add_le_add (one θ tilt) (one γ le_rfl)).trans_eq (by ring))

theorem frame_rate_hole {v : Point → ℝ} {z : Point} (speed : |v z| ≤ 1 / 2) (γ : ℝ) :
    |1 + frameRate γ v z| ≤ 2 := by
  rw [show 1 + frameRate γ v z = cos γ - sin γ * v z by unfold frameRate; ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact (add_le_add (abs_cos_le_one γ) (mul_le_mul (abs_sin_le_one γ) speed
    (abs_nonneg _) zero_le_one)).trans (by norm_num)

end SquarePacking.WastedSpace.SharpWaste.Gap
