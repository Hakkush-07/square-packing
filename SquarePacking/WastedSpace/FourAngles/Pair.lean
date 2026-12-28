module

public import SquarePacking.WastedSpace.FourAngles.Ordinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pairing the two ordinary layers -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def middle (z p : ℝ) := z + (2 - z) * p
def afterPair (z p : ℝ) := (1 - p ^ 2) * z + 4 * p + 2 * p ^ 2

theorem first_value (z p : ℝ) : nextValue false z p = middle z p + side true := by
  simp [nextValue, direction, side, factor, middle]
  ring

theorem second_value (z p : ℝ) : nextValue true (middle z p) p = afterPair z p := by
  simp [nextValue, direction, side, factor, middle, afterPair]
  ring

theorem middle_bounds {f : Frame} {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1 / 5) :
    middle z f.p ∈ Icc 0 (1 / 4) := by
  unfold middle
  constructor <;> linarith only [lo,hi,mul_nonneg lo f.pnn,f.psmall,
    mul_nonneg (show 0 ≤ 2 - z by linarith) f.pnn]

/-- The two-layer recurrence, including the output width and charge.
The first layer is on the right and the second is on the left. -/
theorem ordinary_pair {f : Frame} {W δ z : ℝ} (tm : f.t * f.m = 1)
    (margin : δ ∈ Icc (100 * f.t) (1 / 100)) (lo : 0 ≤ z) (hi : z ≤ 1 / 5)
    (w : W ∈ window f δ z) :
    ∃ d ∈ Icc (3 / 2 * (f.m : ℝ)) (4 * f.m),
      W - 2 + f.t * d ∈ window f δ (afterPair z f.p) ∧
      ∀ H loss : ℝ, 5 * f.m ≤ H →
        Fills f (W - 2 + f.t * d) (H - d) (afterPair z f.p) loss →
        Fills f W H z (charge f δ z + charge f δ (middle z f.p) + loss) := by
  have zero : z + side false = z := by simp [side]
  obtain ⟨a,ha,wa,right⟩ := ordinary (f := f) (W := W) false tm margin lo
    (by linarith : z ≤ 1 / 4) (by rwa [zero])
  rw [first_value] at wa right
  rw [zero] at right
  obtain ⟨midlo,midhi⟩ := middle_bounds (f := f) lo hi
  obtain ⟨b,hb,wb,left⟩ := ordinary true tm margin midlo midhi wa
  have width : W - 1 + f.t * a - 1 + f.t * b = W - 2 + f.t * (a + b) := by ring
  rw [second_value,width] at wb left
  refine ⟨a + b, ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩,wb,?_⟩
  intro H loss height tail
  rw [add_assoc]
  apply right H _ (by linarith [f.mlarge])
  apply left _ _ (by linarith [ha.2])
  rwa [sub_sub]

end SquarePacking.WastedSpace.FourAngles
