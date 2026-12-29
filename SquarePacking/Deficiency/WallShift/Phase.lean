module

public import SquarePacking.Deficiency.WallShift.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the linear correction from a shifted phase

The sign is fixed by multiplying by the same character at the two
ends. The loss for the mean deviation is exactly 4/(2 − λ). -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

def corrected (ζ : ℝ → ℂ) (s v : ℝ) := ζ v * gridPhase (s * v)

def difference (ζ : ℝ → ℂ) (p h v : ℝ) :=
  ENNReal.ofReal ‖ζ (v + h) - ζ v * gridPhase (-p)‖

def meanDeviation (ζ : ℝ → ℂ) (s d t : ℝ) :=
  ENNReal.ofReal (d / 2) * deviation (corrected ζ s) (1 / d) t

theorem remove_correction (ζ : ℝ → ℂ) {s h p : ℝ} (target : s * h = p) (v : ℝ) :
    difference ζ p h v = jump (corrected ζ s) h v := by
  unfold difference jump corrected
  rw [← mul_one ‖_ - _‖, ← norm_gridPhase (s * (v + h)), ← norm_mul, sub_mul,
    mul_assoc (ζ v), ← gridPhase_add, show -p + s * (v + h) = s * v by linarith]

theorem fixed_shift {ζ : ℝ → ℂ} (m : Measurable ζ) (unit : ∀ x, ‖ζ x‖ ≤ 1)
    (a b : ℝ) {d s h p lam : ℝ} (pd : 0 < d) (step : |h| = lam / d)
    (small : lam < 2) (target : s * h = p) :
    (∫⁻ v in Icc a b, difference ζ p h v) ≤
      ENNReal.ofReal (4 / (2 - lam)) * (∫⁻ t in Icc a b, meanDeviation ζ s d t) +
        ENNReal.ofReal (4 / d) := by
  have mc : Measurable (corrected ζ s) :=
    m.mul (continuous_gridPhase.comp (continuous_const.mul continuous_id')).measurable
  have bound (x : ℝ) : ‖corrected ζ s x‖ ≤ 1 := by
    rw [corrected, norm_mul, norm_gridPhase, mul_one]
    exact unit x
  have len : 2 * (1 / d) - |h| = (2 - lam) / d := by rw [step]; ring
  have pos : 0 < 2 - lam := by linarith
  have room : |h| < 2 * (1 / d) := sub_pos.mp (len.symm ▸ (div_pos pos pd))
  simp_rw [remove_correction ζ target]
  apply (from_windows mc bound a b room).trans_eq
  unfold meanDeviation
  rw [len, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show 4 * (1 / d) = 4 / d by ring,
    show 2 / ((2 - lam) / d) = 4 / (2 - lam) * (d / 2) by field_simp; norm_num]

end SquarePacking.Deficiency.WallShift
