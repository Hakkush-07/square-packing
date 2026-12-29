module

public import SquarePacking.Deficiency.ShortSlope.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorbing the short height error at the clipping floor

At fixed mass ratio R and row bound B ≤ X β the cost divided by β
is small with L, D N, δ and β. The estimate also covers β = 0. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

def price (R X : ℝ) := (440 + (128 + 8 * R * (384 * R + 64)) * X) * X

theorem cost_le {R X D L N B δ e β : ℝ} (nr : 0 ≤ R) (nx : 0 ≤ X)
    (nb : 0 ≤ B) (ne : 0 ≤ e)
    (row : B ≤ X * β) (scale : β ≤ e) (angle : δ ≤ e)
    (change : L ≤ e) (width : D * L ≤ R) (osc : D * N ≤ e) :
    4 * (12 * L * B + 32 * B ^ 2 + 2 * heightError D L N R B) +
      2 * endpointError B L δ ≤ price R X * e * β := by
  let A := 372 * L + 60 * δ + 8 * (D * N)
  let C := 128 + 8 * (D * L) * (384 * R + 64)
  have h : A ≤ 440 * e := by unfold A; linarith
  have k : C ≤ 128 + 8 * R * (384 * R + 64) := by
    unfold C
    gcongr
  have small : B ≤ X * e := row.trans (mul_le_mul_of_nonneg_left scale nx)
  have le := add_le_add h (mul_le_mul k small nb (by positivity))
  calc
    _ = (A + C * B) * B := by unfold A C heightError endpointError; ring
    _ ≤ (440 * e + (128 + 8 * R * (384 * R + 64)) * (X * e)) * (X * β) :=
      mul_le_mul le row nb (by positivity)
    _ = _ := by unfold price; ring

end SquarePacking.Deficiency.ShortSlope
