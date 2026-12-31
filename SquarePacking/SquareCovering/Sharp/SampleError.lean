module

public import SquarePacking.SquareCovering.Sharp.CoverScale
public import SquarePacking.SquareCovering.Sharp.MomentPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rescaling all errors on the common sample -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {q s c u M T l w B f x X E Δ A V₀ δ G C R N : ℝ}

theorem sample_error {a : ℝ} {size lines flux joint approx : ℝ≥0∞}
    (h : Thresholds q s c u M T l w B f)
    (d : ComparisonScale x q s u M T l w δ A V₀ G C R N)
    (pd : 0 < δ) (dw : δ ≤ w) (pc : 0 < C) (pr : 0 < R) (pn : 0 < N)
    (sx : x ^ 36 ≤ X) (gap : X = Δ * x ^ 72) (ne : 0 ≤ E) (ce : E ≤ 20 * X)
    (pa : 0 < a) (ba : a ≤ 100)
    (cs : size ≤ ENNReal.ofReal (4 * (s * Δ) / (u * (1 / x ^ 48)) ^ 2))
    (cl : lines ≤ ENNReal.ofReal (B * X)) (cf : flux ≤ ENNReal.ofReal (B * X))
    (cj : joint ≤ ENNReal.ofReal (w * l / 20 * E / (1 / x ^ 24) ^ 2))
    (cg : approx ≤ ENNReal.ofReal (w * (l * x ^ 48) * X)) :
    let p := l * x ^ 48
    let e := 1 / x ^ 24
    let D := 1 / x ^ 48
    comparisonCost (p * e ^ 2 * a) (peakScale a * e) (w * e) (M * D) (1 / x ^ 17) (T * e) w p
      (sectionCharge x E T) δ (M * D) (u * D) (s * Δ) (2 * x ^ 25) w size lines joint approx
      (fieldLoss C (x ^ 8) E T e N R) flux 0 0 ≤
      ENNReal.ofReal (remainder M u B T (sizeFactor s u) l w * (p * e * X)) := by
  intro p e D
  have hx : 0 < x := by linarith [d.big]
  have ox : 1 ≤ x := by linarith [d.big]
  have px := (pow_pos hx 36).trans_le sx
  have pm : 0 < M := by linarith [h.cap]
  have pt := h.tilt
  have pu := h.trim
  have pw := h.tol
  have pl := h.step
  have pp : 0 < p := by unfold p; positivity
  have pe : 0 < e := by unfold e; positivity
  have pos : 0 < D := by unfold D; positivity
  have sw : w ≤ 1 := by linarith [h.small, h.fine]
  have len : p * e ^ 2 = l := by unfold p e; field_simp
  have nz : 0 ≤ sectionCharge x E T := by
    have := gridLoss_nonneg hx ne
    have pt' := transportFactor_pos
    unfold sectionCharge widthLoss
    positivity
  have ss : 4 * (s * Δ) / (u * D) ^ 2 ≤ sizeFactor s u * (X / e) :=
    le_of_eq (by unfold sizeFactor D e; rw [gap]; field_simp)
  obtain ⟨_, bd, _⟩ := peakScale_spec pa ba
  have cut : peakScale a * e / 8 + w * e / 2 ≤ 5 * e := by
    linarith only [mul_le_mul_of_nonneg_right bd pe.le, mul_le_mul_of_nonneg_right sw pe.le, pe]
  have cap : p * e ^ 2 * a / (peakScale a * e) ≤ 4 * p * e := by
    rw [peak_price pa ba pe]
    linarith only [mul_le_mul_of_nonneg_left bd (mul_pos pp pe).le]
  have sc : p * e ^ 2 * a ≤ l * 100 := by rw [len]; gcongr
  refine comparison_error h.lines h.size pt pm pu pe px pp pw pd nz pos (by positivity)
    dw d.cap (section_bound ox sx ce pt d.sectionFee) ss d.step (by positivity) d.ratio sw
    pl len d.cut cut cap sc d.cube (field_bound ox px ne ce pc pr pn pt d.area)
    cl cf (cs.trans (ENNReal.ofReal_le_ofReal ss)) (cj.trans ?_) cg d.size
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ce
    (show 0 ≤ w * l / 20 by positivity)) (sq_nonneg _)).trans_eq (by unfold p; field_simp)

end SquarePacking.SquareCovering.Sharp
