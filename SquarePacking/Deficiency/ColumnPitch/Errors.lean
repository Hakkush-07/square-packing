module

public import SquarePacking.Deficiency.ColumnPitch.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error allowances before any phase or row choices -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k : ℕ} {P : Packing (Fin n) k k}

namespace Band

variable (D : Band P) {j : ℕ}

def shortfall (j : ℕ) := gap P (D.tiles j) (j + 1 / 2) D.l D.u

def pitchError (j : ℕ) := drift D.m (D.τ j) (D.d j) (D.shortfall j)

/-- This covers the displacement on either face and the clearance
needed to test disjointness horizontally. -/
def cost (j : ℕ) := D.pitchError j + D.d j + D.τ j ^ 2 + 8 * D.m * D.τ j

def tiltError (j : ℕ) := D.d j + D.τ j ^ 2

def phaseError (j : ℕ) := D.pitchError j + D.τ j

theorem shortfall_nn (j : ℕ) : 0 ≤ D.shortfall j := gap_nn ..

theorem le_pitchError (hj : j < k) : D.shortfall j ≤ D.pitchError j := by
  unfold pitchError drift
  linarith only [D.nd _ hj, mul_nonneg D.nm (D.column hj).nn]

theorem pitchError_nn (hj : j < k) : 0 ≤ D.pitchError j :=
  (D.shortfall_nn _).trans (D.le_pitchError hj)

theorem le_cost (hj : j < k) : D.pitchError j ≤ D.cost j := by
  unfold cost
  linarith only [D.nd _ hj, sq_nonneg (D.τ j), mul_nonneg D.nm (D.column hj).nn]

theorem cost_nn (hj : j < k) : 0 ≤ D.cost j := (D.pitchError_nn hj).trans (D.le_cost hj)

theorem angle_fit (hj : j < k) {i : Fin n} (hi : i ∈ D.tiles j) :
    abs ((P.tile i).inclination - |D.b j|) ≤ D.tiltError j := by
  let q := P.tile i
  have near := D.near j hj i hi
  have err := slope_error ((D.column hj).tiny hi)
  have sq := pow_le_pow_left₀ q.inclination_nonneg (D.angle j hj i hi) 2
  have a := (abs_sub_abs_le_abs_sub (slope q) (D.b j)).trans near
  have b := (abs_sub_abs_le_abs_sub (D.b j) (slope q)).trans ((abs_sub_comm ..).le.trans near)
  have c := (abs_sub_abs_le_abs_sub (slope q) (Real.sin q.signedAngle)).trans err
  rw [tiltError, abs_le]
  constructor <;> linarith only [sq, a, b, c, sin_le q, inclination_le_slope q,
    sq_nonneg (D.τ j)]

theorem position (hj : j < k) {i : Fin n} (hi : i ∈ D.tiles j) :
    |faceX (P.tile i) (-1) - (j : ℝ)| + |slope (P.tile i)| ≤
      3 * (|(P.tile i).center.1 - (j + 1 / 2 : ℝ)| + (P.tile i).inclination) := by
  let q := P.tile i
  have a := (D.column hj).tiny hi
  have c := cos_loss q
  have h := mul_le_mul_of_nonneg_left a q.inclination_nonneg
  have r := slope_bound a
  have w := abs_le.mp (le_refl |q.center.1 - (j + 1 / 2 : ℝ)|)
  rw [← le_sub_iff_add_le, abs_le]
  unfold faceX
  constructor <;> linarith only [h, c, r, w.1, w.2, Real.cos_le_one q.signedAngle,
    abs_nonneg (q.center.1 - (j + 1 / 2 : ℝ)), q.inclination_nonneg]

/-- A bound on the two face heights using the same travel, even if
the row was chosen far from the line's reference tile. -/
theorem face_heights (hj : j < k) {i : Fin n} (hi : i ∈ D.tiles j) {y : ℝ}
    (fit : |(P.tile i).center.2 - (y + D.b j / 2)| ≤ D.pitchError j) :
    Facing (P.tile i) (-1) j y (4 * D.m) (D.cost j) ∧
      Facing (P.tile i) 1 (j + 1 : ℝ) (y + D.b j) (4 * D.m) (D.cost j) := by
  let q := P.tile i
  have a := (D.column hj).tiny hi
  have ang := D.angle _ hj i hi
  have b := D.cap _ hj
  have low := D.nm
  have pos : 0 < Real.cos q.signedAngle := by linarith only [cos_lower a]
  have sq := pow_le_pow_left₀ q.inclination_nonneg ang 2
  have c := cos_loss q
  have loss := mul_le_mul_of_nonneg_left a q.inclination_nonneg
  have cl := abs_le.mp (D.center j hj i hi)
  have sl := slope_bound a
  have err : |Real.sin q.signedAngle - D.b j| ≤ D.τ j ^ 2 + D.d j := by
    apply (abs_sub_le _ (slope q) _).trans
    rw [abs_sub_comm (Real.sin q.signedAngle)]
    exact add_le_add ((slope_error a).trans sq) (D.near j hj i hi)
  have trim : (1 - Real.cos q.signedAngle) / 2 +
      2 * (4 * D.m) * |Real.sin q.signedAngle| ≤ D.cost j := by
    unfold cost
    linarith only [c, sq, sq_nonneg (D.τ j), D.pitchError_nn hj, D.nd j hj,
      mul_le_mul_of_nonneg_left ((sin_le q).trans ang) low]
  have e := abs_le.mp err
  have near := abs_le.mp fit
  constructor
  all_goals
    refine ⟨pos, ?_, ?_, trim⟩
    · rw [← le_sub_iff_add_le, abs_le]
      unfold faceX
      constructor <;> linarith only [cl.1, cl.2, sl, c, Real.cos_le_one q.signedAngle,
        loss, ang, b, low]
    · rw [abs_le]
      unfold faceY cost
      constructor <;> linarith only [near.1, near.2, e.1, e.2, D.nd j hj,
        sq_nonneg (D.τ j), mul_nonneg low (D.column hj).nn]

end Band

end SquarePacking.Deficiency.ColumnPitch
