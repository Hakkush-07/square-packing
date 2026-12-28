module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StripScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width and count criteria independent of the chosen flow -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real

variable {x H θ p q σ W D M : ℝ} {ι : Type} {I : Finset ι} {a b : ι → ℝ}

/-- A given tolerance allows both small total entering width and
a small number of strips on the scale of the buffer. -/
def Thin (I : Finset ι) (a b : ι → ℝ) (x H θ : ℝ) :=
  (∑ i ∈ I, ENNReal.ofReal (b i - a i)) +
    I.card * ENNReal.ofReal (2 * (H + 20) * x ^ 12) ≤ ENNReal.ofReal (θ / 2 * x ^ 24)

theorem Thin.projection {v : Point → ℝ} (thin : Thin I a b x H θ)
    (hx : 1 ≤ x) (pt : 0 < θ) (flux : (∫⁻ u, lineFlux v u) ≤ ENNReal.ofReal (θ / 6 * x ^ 24)) :
    stripCost (v := v) I a b (H * x ^ 12 + 2 * (3 * x ^ 2 + 7)) +
      2 * (∫⁻ u, lineFlux v u) ≤ ENNReal.ofReal (θ * x ^ 24) := by
  have width : (2 : ℝ≥0∞) * ENNReal.ofReal (H * x ^ 12 + 2 * (3 * x ^ 2 + 7)) ≤
      ENNReal.ofReal (2 * (H + 20) * x ^ 12) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [one_le_pow₀ (n := 12) hx,pow_le_pow_right₀ hx (by decide : 2 ≤ 12)]
  unfold stripCost
  rw [mul_assoc,← add_assoc,add_assoc (_ + _)]
  apply (add_le_add ((add_le_add le_rfl (mul_le_mul_right width _)).trans thin)
    (add_le_add flux (mul_le_mul_right flux 2))).trans
  rw [two_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

/-- A width of at most one principal scale suffices for the low cells. -/
theorem strip_low_scaled (hx : 1 ≤ x) (pt : 0 < θ) (st : θ ≤ 1) (big : 1 / θ ≤ x)
    (ns : σ ∈ Icc 0 θ) (pp : 0 ≤ p) (height : p * x ^ 6 ≤ D)
    {c : ℝ≥0∞} (lost : c ≤ ENNReal.ofReal (θ * x ^ 24)) :
    stripLow p x σ c ≤ ENNReal.ofReal (labelFactor D 1 0 0 * θ * x ^ 18) := by
  have width : c ≤ ENNReal.ofReal (2 * (1 * x ^ 24 + 3 * x ^ 2 + 7 + 0 * 0)) :=
    lost.trans (ENNReal.ofReal_le_ofReal (by
      linarith [mul_le_mul_of_nonneg_right st (show 0 ≤ x ^ 24 from by positivity),
        one_le_pow₀ (n := 24) hx,sq_nonneg x]))
  apply le_trans _ (labels_scaled hx pt big ns zero_le_one (le_refl 0) (le_refl 0) pp
    height (le_refl 0) (by simp))
  exact mul_le_mul_right (add_le_add (mul_le_mul_right width _) le_rfl) _

end SquarePacking.WastedSpace.SharpWaste.Gap
