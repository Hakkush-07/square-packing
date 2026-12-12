module

public import SquarePacking.Piercing.Planar.Periodic.Disks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Circumcentre heights on the two sides of a chord

Take a chord with endpoints (±t/2,0) and a circle centred at (0,p).
The side-height formula measures towards the third vertex. It therefore
returns p above the chord and −p below it.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

def onChordCircle (t p : ℝ) (z : Point 2) : Prop :=
  t ^ 2 / 4 + p ^ 2 = z 0 ^ 2 + (z 1 - p) ^ 2

variable {t p : ℝ} {z : Point 2}

private theorem chord_squares (hc : onChordCircle t p z) :
    √((z 0 + t / 2) ^ 2 + z 1 ^ 2) ^ 2 + √((z 0 - t / 2) ^ 2 + z 1 ^ 2) ^ 2 - t ^ 2 =
      4 * z 1 * p := by
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
  unfold onChordCircle at hc
  linarith only [hc]

theorem chord_height (ht : 0 < t) (hz : 0 < z 1) (hc : onChordCircle t p z) :
    sideHeight t (√((z 0 + t / 2) ^ 2 + z 1 ^ 2)) (√((z 0 - t / 2) ^ 2 + z 1 ^ 2))
      (t * z 1 / 2) = p := by
  rw [sideHeight, chord_squares hc]
  field_simp
  ring

theorem chord_height_below (ht : 0 < t) (hz : z 1 < 0) (hc : onChordCircle t p z) :
    sideHeight t (√((z 0 + t / 2) ^ 2 + z 1 ^ 2)) (√((z 0 - t / 2) ^ 2 + z 1 ^ 2))
      (-t * z 1 / 2) = -p := by
  rw [sideHeight, chord_squares hc]
  field_simp [hz.ne]
  ring

end SquarePacking.Piercing.Planar
