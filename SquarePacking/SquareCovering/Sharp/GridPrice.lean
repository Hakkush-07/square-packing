module

public import SquarePacking.SquareCovering.Sharp.CheapDirection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping both grid prices tied to the six costs -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ x X q w B f α T N β θ C R μ : ℝ}
    {V : AxisProfiles t L δ .vertical} {H : AxisProfiles t L δ .horizontal}
    {ν : ↥V.I → Measure ℝ}

theorem AxisProfiles.Located.ends {d : TransportDirection} {A : AxisProfiles t L δ d}
    (loc : A.Located x B f) (hx : 2 ≤ x) : A.s ≤ -12 ∧ L + 13 ≤ A.r := by
  have : 2 ≤ x ^ 25 := hx.trans (le_self_pow₀ (by linarith) (by decide))
  exact ⟨by linarith [loc.start], by linarith [loc.stop]⟩

private theorem real_sum {U V W : ℝ≥0∞} {E : ℝ} (nn : 0 ≤ E)
    (cheap : U + V + W ≤ ENNReal.ofReal E) :
    U.toReal + V.toReal + W.toReal ≤ E ∧ ENNReal.ofReal W.toReal = W := by
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cheap
  obtain ⟨uv, fw⟩ := ENNReal.add_ne_top.mp fin
  obtain ⟨fu, fv⟩ := ENNReal.add_ne_top.mp uv
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top cheap
  rw [ENNReal.toReal_add uv fw, ENNReal.toReal_add fu fv, ENNReal.toReal_ofReal nn] at h
  exact ⟨h, ENNReal.ofReal_toReal fw⟩

theorem Comparison.price (P : Comparison V H x B f α T N β θ C R μ q ν)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (hx : 2 ≤ x) (px : 0 < X)
    (ce : (n - L ^ 2 : ℝ) ≤ 20 * X) (pq : 0 < q) (sq : q ≤ 1)
    (sw : w ≤ q / 10000000) (pf : 0 < f) (sf : 80 * f * (diskArea 200).toReal ≤ w) :
    ∃ a Y Z : ℝ, q ≤ a ∧ a ≤ 100 ∧ 0 ≤ Y ∧ 0 ≤ Z ∧
      2 * (a - q) * X + (Y + Z) ≤ (1 + 2 * q) * (n - L ^ 2 : ℝ) ∧
      ENNReal.ofReal Z = V.returns T (1 / x ^ 24) ν ∧
      (∑ i, x ^ 8 * (V.Q i).price V.F (edge (x ^ 8) i) μ) ≤ (a - 3 * q / 4) * X ∧
      ∀ a b, horizontalCost H.F (x ^ 8) μ H.Q a b ≤ Y / 2 + w * X := by
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [pow_two] using c.area_le_card hl hl)
  have pw := pow_pos (show 0 < x by linarith) 8
  obtain ⟨vs, vr⟩ := P.vert.ends hx
  obtain ⟨hs, hr⟩ := P.horiz.ends hx
  have low := AxisProfiles.floor_sum (A := V) c hl (by linarith) pw pf.le P.v.grid P.vert.floor
  have high := AxisProfiles.floor_sum (A := H) c hl (by linarith) pw pf.le P.h.grid P.horiz.floor
  have fe : 2 * f * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) ≤ w * X / 2 := by
    linarith only [mul_le_mul_of_nonneg_right sf px.le,
      mul_le_mul_of_nonneg_left ce (show 0 ≤ f * (diskArea 200).toReal by positivity)]
  obtain ⟨bill, eq⟩ := real_sum (by positivity) P.cheap
  let a := (V.lowCost (x ^ 8) μ).toReal / (2 * X) + q
  have qa : q ≤ a := le_add_of_nonneg_left (by positivity)
  have price : (V.lowCost (x ^ 8) μ).toReal = 2 * (a - q) * X := by
    unfold a; field_simp; ring
  rw [price, add_assoc] at bill
  have bound : (1 + 2 * q) * (n - L ^ 2 : ℝ) ≤ 60 * X :=
    (mul_le_mul_of_nonneg_left ce (by positivity)).trans (by nlinarith)
  refine ⟨a, _, _, qa, ?_, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, bill, eq, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ px
    have h := (le_add_of_nonneg_right (add_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)).trans (bill.trans bound)
    nlinarith
  · rw [AxisProfiles.low_price pw P.v.finite, price]
    linarith only [low, fe, mul_le_mul_of_nonneg_right sw px.le, mul_pos pq px]
  · intro a b
    exact (AxisProfiles.high_price pw P.h.finite a b).trans
      (by linarith only [high, fe])

end SquarePacking.SquareCovering.Sharp
