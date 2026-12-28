module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PackingReturn
public import SquarePacking.WastedSpace.SharpWaste.Spans.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convert the physical return to the units of the span estimate

The area cost is divided by the displacement as well as the
waste scale. The cost of wall and mask motion is already a rate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

theorem normalized_return {H N Z U : ℝ≥0∞} {h E : ℝ} (ph : 0 < h) (pe : 0 < E)
    (finite : N ≠ ∞) (rate : Z ≠ ∞) (area : U ≠ ∞)
    (bill : 2 * H ≤ ENNReal.ofReal h * (N + Z) + 2 * U) :
    normalized (h * E) H ≤ normalized E N / 2 +
      (normalized E Z / 2 + normalized (h * E) U) := by
  have n := ENNReal.add_ne_top.mpr ⟨finite,rate⟩
  have c : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have f := ENNReal.mul_ne_top ENNReal.ofReal_ne_top n (a := ENNReal.ofReal h)
  have g := ENNReal.mul_ne_top c area
  have k := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f,g⟩) bill
  rw [ENNReal.toReal_add f g,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add finite rate,ENNReal.toReal_ofReal ph.le,ENNReal.toReal_ofNat] at k
  simp only [normalized,ENNReal.toReal_div,ENNReal.toReal_ofReal pe.le,
    ENNReal.toReal_ofReal (mul_pos ph pe).le]
  field_simp
  linarith only [k]

/-- Apply this after bounding the rate and area errors with the stage parameters.
No convergence of the normalized comparison mass is required. -/
theorem return_limit {H N Z U : ℕ → ℝ≥0∞} {h E : ℕ → ℝ}
    (pos : ∀ᶠ j in atTop, 0 < h j ∧ 0 < E j)
    (fin : ∀ᶠ j in atTop, N j ≠ ∞ ∧ Z j ≠ ∞ ∧ U j ≠ ∞)
    (bill : ∀ᶠ j in atTop, 2 * H j ≤ ENNReal.ofReal (h j) * (N j + Z j) + 2 * U j)
    (rate : Tendsto (fun j => normalized (E j) (Z j)) atTop (nhds 0))
    (area : Tendsto (fun j => normalized (h j * E j) (U j)) atTop (nhds 0))
    {s : ℝ} (ps : 0 < s) :
    ∀ᶠ j in atTop, normalized (h j * E j) (H j) ≤ normalized (E j) (N j) / 2 + s := by
  have error := (rate.div_const 2).add area
  rw [zero_div,zero_add] at error
  filter_upwards [pos,fin,bill,error.eventually (gt_mem_nhds ps)] with j p f b u
  exact (normalized_return p.1 p.2 f.1 f.2.1 f.2.2 b).trans
    (add_le_add le_rfl (le_of_lt u))

end SquarePacking.WastedSpace.SharpWaste.Spans
