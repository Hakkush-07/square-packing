module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Weighted
public import SquarePacking.WastedSpace.SharpWaste.Spans.TwoSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normalized first moment on a single span

Use the height measure divided by R and the pair measure divided by
hE. The phase contribution then carries the factor 1/e. The peak
M in the height integral is measured in units of e.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {a D e b f : ℝ}

theorem moment_le {z M J : Ω → ℝ}
    (pd : 0 < D) (iz : Integrable z m) (im : Integrable M m)
    (bounds : ∀ᵐ y ∂m, z y ∈ Icc 0 a ∧ 0 ≤ M y ∧ z y ≤ J y)
    (iw : Integrable (fun y => weight D (M y) * J y) m) :
    (∫ y, z y ∂m) ≤ a / D * (∫ y, M y ∂m) + ∫ y, weight D (M y) * J y ∂m := by
  rw [← integral_const_mul,← integral_add (im.const_mul _) iw]
  apply integral_mono_ae iz ((im.const_mul _).add iw)
  filter_upwards [bounds] with y h
  obtain ⟨z',nm,j⟩ := h
  apply (weight_loss pd nm z'.1 z'.2).trans
  simp only [Pi.add_apply,div_mul_eq_mul_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left j (weight_range pd nm).1)

theorem energy_le {z : Ω → ℝ} (iz : Integrable z m)
    (iz2 : Integrable (fun y => z y ^ 2) m) (bounds : ∀ᵐ y ∂m, z y ∈ Icc 0 a) :
    (∫ y, z y ^ 2 ∂m) ≤ a * (∫ y, z y ∂m) := by
  rw [← integral_const_mul]
  apply integral_mono_ae iz2 (iz.const_mul _)
  filter_upwards [bounds] with y h
  rw [sq]
  exact mul_le_mul_of_nonneg_right h.2 h.1

/-- The error from both large angles and the discrepancy from the long profile
are multiplied by the same angle cap. -/
theorem secant_integral {M p x y : Ω → ℝ}
    (pd : 0 < D) (pe : 0 < e) (nf : 0 ≤ f) (small : b * e ≤ 1 / 2)
    (bounds : ∀ᵐ t ∂m, 0 ≤ M t ∧ p t ≤ M t ∧
      x t ∈ Icc 0 (b * e) ∧ y t ∈ Icc 0 (b * e))
    (i : Integrable (fun t => weight (D * e) (M t) * rise (x t) (y t)) m)
    (j : Integrable (fun t => jumpPart (f * e) (x t) (y t)) m)
    (l : Integrable (fun t => |y t - x t|) m)
    (k : Integrable (fun t => jointPart (f * e) (x t) (y t) + max (y t - p t) 0) m) :
    (∫ t, weight (D * e) (M t) * rise (x t) (y t) ∂m) / e ≤
      (D / 8 + f / 2) * (∫ t, jumpPart (f * e) (x t) (y t) ∂m) +
      (2 * f + 2 * b^3 * e^2) * (∫ t, |y t - x t| ∂m) +
      b * (∫ t, jointPart (f * e) (x t) (y t) + max (y t - p t) 0 ∂m) := by
  have s := (j.const_mul (D * e / 8 + f * e / 2)).add (l.const_mul (2 * (f * e) + 2 * (b * e)^3))
  have t := k.const_mul (b * e)
  have u := integral_mono_ae i (s.add t) (by
    filter_upwards [bounds] with r c
    exact weighted_secant (mul_pos pd pe) c.1 c.2.1 (mul_nonneg nf pe.le)
      c.2.2.1 c.2.2.2 small)
  rw [integral_add' s t,integral_add' (j.const_mul _) (l.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at u
  rw [div_le_iff₀ pe]
  linarith only [u]

end SquarePacking.WastedSpace.SharpWaste.Spans
