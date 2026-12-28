module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the sign of the width increment modulo one
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

/-- The step is oriented so the fractional increment is positive.
A negative increment must then lose almost a full period. -/
theorem tick_alternatives {t h d e ζ : ℝ} {k : ℤ}
    (nt : 0 ≤ t) (pz : 0 < ζ) (sz : ζ ≤ 1 / 4)
    (upper : t * h ≤ ζ * (1 + ζ)) (small : e ≤ ζ ^ 2)
    (tick : |t * d - (ζ + k)| ≤ e) :
    (1 - 2 * ζ) * h ≤ d ∨ h ≤ (4 * ζ) * (-d) := by
  obtain ⟨lo,hi⟩ := abs_le.mp tick
  by_cases nk : 0 ≤ k
  · have nn : (0 : ℝ) ≤ k := by exact_mod_cast nk
    have pt : 0 < t := by
      by_contra! bad
      rw [le_antisymm bad nt,zero_mul] at lo
      nlinarith
    left
    apply le_of_mul_le_mul_left _ pt
    rw [mul_left_comm]
    have h' := mul_le_mul_of_nonneg_left upper (by linarith : 0 ≤ 1 - 2*ζ)
    nlinarith only [h',lo,nn,small,sq_nonneg ζ,pow_nonneg pz.le 3]
  have neg : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have big : 1 / 2 ≤ t * (-d) := by nlinarith
  have pt : 0 < t := by
    by_contra! bad
    rw [le_antisymm bad nt,zero_mul] at big
    norm_num at big
  right
  apply le_of_mul_le_mul_left _ pt
  rw [mul_left_comm t (4 * ζ)]
  nlinarith [mul_le_mul_of_nonneg_left big pz.le]

/-- A wrap therefore costs at most a fraction 4ζ of the reverse test.
The two quantities on the right can be integrated independently. -/
theorem tick_price {t h d e ζ C τ B : ℝ} {k : ℤ} {U V : ℝ≥0∞}
    (ph : 0 < h) (nt : 0 ≤ t) (pz : 0 < ζ) (sz : ζ ≤ 1 / 4)
    (upper : t * h ≤ ζ * (1 + ζ)) (small : e ≤ ζ ^ 2)
    (tick : |t * d - (ζ + k)| ≤ e) (pc : 0 < C)
    (cost : C * τ + 2 * B ≤ 2 * ζ * (C * h))
    (pos : ENNReal.ofReal (C * (d - τ) - 2 * B) ≤ U)
    (neg : ENNReal.ofReal (C * (-d - τ) - 2 * B) ≤ V) :
    ENNReal.ofReal ((1 - 4 * ζ) * (C * h)) ≤ U + ENNReal.ofReal (4 * ζ) * V := by
  rcases tick_alternatives nt pz sz upper small tick with forward|back
  · exact le_add_right ((ENNReal.ofReal_le_ofReal (by
      linarith only [cost,mul_le_mul_of_nonneg_left forward pc.le])).trans pos)
  apply le_add_left
  apply le_trans _ (mul_le_mul_right neg _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := mul_le_mul_of_nonneg_left back pc.le
  have h₂ := mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 4 * ζ)
  have h₃ := mul_le_of_le_one_left (show 0 ≤ 2 * ζ * (C * h) by positivity)
    (by linarith : 4*ζ ≤ 1)
  linarith only [h₁,h₂,h₃,show 0 ≤ ζ * C * h by positivity]

end SquarePacking.WastedSpace.SharpWaste.Gap
