module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LineExceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area hypotheses for the half-period test -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b l u t h ε : ℝ} {B : Set Point}

/-- h is the distance between the two rows. The threshold t is a
constant times the angular separation. Outside B the points are high
and a horizontal phase comparison will be available. -/
structure FrameBudget (q : ι → UnitSquare) (H : Finset ι) (a b l u t h ε : ℝ)
    (B : Set Point) : Prop where
  width : 0 < b - a
  tall : 2 * h ≤ u - l
  period : 10 ≤ h
  tol : 0 < ε
  small : ε ≤ 1 / 32
  pos : 0 < t
  scale : t * h ≤ 1
  rule : OneClass q H t
  waste : volume (paddedHoles q a b l u) ≤
    ENNReal.ofReal (t * ε ^ 2 * min (b - a) (u - l) / 100)
  measurable : MeasurableSet B
  bad : volume B ≤ ENNReal.ofReal (ε ^ 2 * (b - a) * (u - l))
  occupied : ∀ x ∈ Icc a b, ∀ y ∈ Icc l u, (x, y) ∉ B →
    ∃ i ∈ H, (x, y) ∈ (q i).openTile

namespace FrameBudget

variable (f : FrameBudget q H a b l u t h ε B)
include f

theorem height : 0 < u - l := by linarith [f.tall,f.period]

theorem step : 0 < h := by linarith [f.period]

theorem cap : t ≤ 1 :=
  (le_mul_of_one_le_right f.pos.le (by linarith [f.period] : 1 ≤ h)).trans f.scale

theorem lines {D : ℝ} (le : min (b - a) (u - l) ≤ D) :
    ENNReal.ofReal 20 * volume (paddedHoles q a b l u) ≤
      ENNReal.ofReal t * ENNReal.ofReal (ε * D) := by
  have pt := f.pos
  have pe := f.tol
  have pd := (lt_min f.width f.height).trans_le le
  apply le_trans (mul_le_mul_of_nonneg_left f.waste (by positivity))
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul pt.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 20 * (t * ε ^ 2 * D / 100) := by gcongr
    _ = t * (ε * D) * (ε / 5) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [f.small])

theorem sections {D : ℝ} (le : min (b - a) (u - l) ≤ D) :
    volume (paddedHoles q a b l u) ≤ ENNReal.ofReal ε * ENNReal.ofReal (ε * D) := by
  have pe := f.tol
  have pd := (lt_min f.width f.height).trans_le le
  have pm := lt_min f.width f.height
  apply f.waste.trans
  rw [← ENNReal.ofReal_mul pe.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1 * ε ^ 2 * D / 100 := by gcongr; exact f.cap
    _ ≤ ε * (ε * D) := by nlinarith [show 0 ≤ ε ^ 2 * D by positivity]

theorem broad :
    ENNReal.ofReal (2 * (h + 10)) * volume (paddedHoles q a b l u) ≤
      ENNReal.ofReal (t * (ε * h) / 20) * ENNReal.ofReal (ε * (u - l)) := by
  have pt := f.pos
  have pe := f.tol
  have ph := f.step
  have pl := f.height
  have pm := lt_min f.width f.height
  apply le_trans (mul_le_mul_of_nonneg_left f.waste (by positivity))
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 5 * h * (t * ε ^ 2 * (u - l) / 100) := by
      have big : 2 * (h + 10) ≤ 5 * h := by linarith [f.period]
      have large := min_le_right (b - a) (u - l)
      gcongr
    _ = _ := by ring

theorem bad_rows :
    OffLines (ε * (u - l)) (fun y =>
      volume ((fun x => (x, y)) ⁻¹' B) ≤ ENNReal.ofReal (ε * (b - a))) := by
  have pe := f.tol
  have pw := f.width
  apply OffLines.rows f.measurable (by positivity)
  rw [← ENNReal.ofReal_mul (by positivity),
    show ε * (b - a) * (ε * (u - l)) = ε ^ 2 * (b - a) * (u - l) by ring]
  exact f.bad

end FrameBudget

end SquarePacking.WastedSpace.SharpWaste.Gap
