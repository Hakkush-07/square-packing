module

public import SquarePacking.Transport.SectionGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Looking horizontally into a tilted square

The sign σ is +1 for the right face and −1 for the left face. Work
in the canonical orientation throughout. All heights are physical.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

def slope (q : UnitSquare) := Real.tan q.signedAngle

def faceX (q : UnitSquare) (σ : ℝ) := q.center.1 + σ / 2 * Real.cos q.signedAngle

def faceY (q : UnitSquare) (σ : ℝ) := q.center.2 + σ / 2 * Real.sin q.signedAngle

def abscissa (q : UnitSquare) (σ y : ℝ) := faceX q σ + (faceY q σ - y) * slope q

/-- The side center is within ε of its nominal height Y. At most ε
more clearance is needed for projection and inward horizontal motion. -/
structure Facing (q : UnitSquare) (σ X Y m ε : ℝ) : Prop where
  cos_pos : 0 < Real.cos q.signedAngle
  close : |faceX q σ - X| + |slope q| ≤ m
  height : |faceY q σ - Y| ≤ ε
  trim : (1 - Real.cos q.signedAngle) / 2 + 2 * m * |Real.sin q.signedAngle| ≤ ε

variable {q : UnitSquare} {σ X Y m ε x y : ℝ}

private theorem coords (hc : 0 < Real.cos q.signedAngle) (σ x y : ℝ) :
    (q.canonical.coord (x, y)).1 =
        σ / 2 + (x - abscissa q σ y) * Real.cos q.signedAngle ∧
      (q.canonical.coord (x, y)).2 * Real.cos q.signedAngle =
        y - faceY q σ - (x - abscissa q σ y) * Real.sin q.signedAngle *
          Real.cos q.signedAngle := by
  have e : abscissa q σ y * Real.cos q.signedAngle =
      faceX q σ * Real.cos q.signedAngle + (faceY q σ - y) * Real.sin q.signedAngle := by
    rw [abscissa, slope, Real.tan_eq_sin_div_cos, add_mul, mul_assoc, div_mul_cancel₀ _ hc.ne']
  simp only [UnitSquare.coord, UnitSquare.canonical, faceX, faceY] at e ⊢
  constructor
  · linarith only [e, congrArg (σ / 2 * ·) (Real.sin_sq_add_cos_sq q.signedAngle)]
  · linarith only [congrArg (· * Real.sin q.signedAngle) e,
      congrArg ((y - q.center.2 - σ / 2 * Real.sin q.signedAngle) * ·)
        (Real.sin_sq_add_cos_sq q.signedAngle)]

theorem Facing.location (F : Facing q σ X Y m ε)
    (hy : |y - Y| ≤ 1 / 2 - 3 * ε) : |abscissa q σ y - X| ≤ m := by
  have ne : 0 ≤ ε := (abs_nonneg _).trans F.height
  have b : |faceY q σ - y| ≤ 1 :=
    (abs_sub_le _ Y _).trans (by rw [abs_sub_comm Y]; linarith [F.height])
  rw [abscissa, add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) b)).trans F.close

/-- A point strictly inwards of the facing side stays inside the open
tile if its horizontal displacement is at most twice the margin. -/
theorem Facing.interior (F : Facing q σ X Y m ε) (sign : σ = 1 ∨ σ = -1)
    (sm : m ≤ 1 / 4) (pe : 0 < ε) (hy : |y - Y| ≤ 1 / 2 - 3 * ε)
    (inward : 0 < σ * (abscissa q σ y - x)) (short : |x - abscissa q σ y| ≤ 2 * m) :
    (x, y) ∈ q.openTile := by
  have hc := F.cos_pos
  obtain ⟨u, v⟩ := coords hc σ x y
  rw [← q.openTile_canonical]
  change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
  constructor
  · rw [u]
    have step := mul_pos inward hc
    have b := mul_le_mul short (Real.abs_cos_le_one q.signedAngle) (abs_nonneg _)
      ((abs_nonneg _).trans short)
    rw [← abs_mul, mul_one] at b
    obtain ⟨l, r⟩ := abs_le.mp b
    rcases sign with rfl | rfl <;> constructor <;> linarith
  · apply abs_lt.mp
    have ab (z : ℝ) : |z| * Real.cos q.signedAngle = |z * Real.cos q.signedAngle| := by
      rw [abs_mul, abs_of_pos hc]
    rw [← mul_lt_mul_iff_left₀ hc, ab, v]
    have b := (abs_sub_le y Y (faceY q σ)).trans (add_le_add hy
      (by rw [abs_sub_comm]; exact F.height : |Y - faceY q σ| ≤ ε))
    apply (abs_sub ..).trans_lt
    rw [abs_mul, abs_mul, abs_of_pos hc]
    have c := mul_le_mul_of_nonneg_right short (abs_nonneg (Real.sin q.signedAngle))
    have d := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg (x - abscissa q σ y))
      (abs_nonneg (Real.sin q.signedAngle))) (Real.cos_le_one q.signedAngle)).trans c
    linarith only [b, F.trim, pe, d]

end SquarePacking.Deficiency.StripCover
