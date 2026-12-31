module

public import SquarePacking.SquareCovering.Sharp.FiniteLower
public import SquarePacking.SquareCovering.Sharp.CoverLines
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The lower coefficient throughout the last range of the covering profile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

/-- Only the last range is needed. There is no loss of uniformity when
the scaled shortfall stays as small as one. -/
theorem last_range_lower {q : ℝ} (pq : 0 < q) (sq : q ≤ 1) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      (coefficient - 62 * q) * SquareCovering.profile L ≤ excess ⊤ L := by
  obtain ⟨A, V₀, G, pa, pv, _, approx⟩ := two_approximations
  obtain ⟨B₁, b₁, lines⟩ := cover_lines
  obtain ⟨B₂, b₂, flux⟩ := cover_flux
  let B := 20 * (B₁ + B₂)
  have pb : 0 < B := by unfold B; positivity
  let s := q / 10000
  have ps : 0 < s := by unfold s; positivity
  obtain ⟨c, u, pc, pu, columns⟩ := column_parameters ps
  obtain ⟨M, T, l, w, f, h⟩ := thresholds pq sq ps le_rfl pc pu pb
  have pm : 0 < M := by linarith [h.cap]
  have pt := h.tilt
  have pw := h.tol
  have pl := h.step
  obtain ⟨L₀, o, select⟩ := columns pw pm
  obtain ⟨δ, α, B₀, C, R, N, pd, hd, dw, pα, sl, _, pC, pr, pn, choose⟩ :=
    cheap_direction pt pw pw h.floor pw pq sq
  obtain ⟨x₀, m, _, _, launch⟩ := span_launch pα (show 0 < w / 3 by positivity)
    (by linarith [h.fine]) pt (show 0 < w * l / 20 by positivity)
  obtain ⟨K, ready⟩ := eventually_atTop.1
    ((comparison_scale h pd A V₀ G C R N).and (choose.and (eventually_ge_atTop x₀)))
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (K ^ 120)] with L hl large
  intro far
  let x := inverseScale L
  let X := SquareCovering.profile L
  let E := excess ⊤ L
  have ol := o.trans hl
  have nl := (zero_le_one.trans ol)
  obtain ⟨hx, scale, gap, side, sx, _⟩ := ratio_scale ol far
  have px : 0 < X := (pow_pos hx 36).trans_le sx
  by_cases ce : E ≤ 20 * X
  case neg =>
    exact (mul_le_mul_of_nonneg_right (by linarith [coefficient_le] : coefficient - 62 * q ≤ 20)
      px.le).trans (le_of_not_ge ce)
  have k : K ≤ x := le_of_pow_le_pow_left₀ (by decide : 120 ≠ 0) hx.le (large.trans scale)
  obtain ⟨d, pick, st⟩ := ready x k
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have ne : 0 ≤ E := excess_nonneg le_top nl
  obtain ⟨t, cov, _⟩ := number_attained le_top L
  obtain ⟨t', V, H, ν, cov', pass, P⟩ := pick cov nl rfl (M * (1 / x ^ 48))
    (fun t s => SpanStart t L x δ α (w / 3) T m s)
    (fun _ cover => (launch cover nl rfl st pd hd d.tilt).2)
  obtain ⟨pair, _⟩ := launch cov' nl rfl st pd hd d.tilt
  obtain ⟨vs, vr⟩ := P.vert.ends (by linarith [d.big])
  obtain ⟨ls, lr⟩ := P.horiz.ends (by linarith [d.big])
  have cost := grid_bounds (by linarith [d.big] : 1 ≤ x) sx ne ce pa pv d.approx
  have straight := (approx cov' nl rfl pd hd d.big (by linarith : V.s ≤ -1)
    (by linarith : V.s + 2 ≤ V.r) d.move P.vert.grid P.v.grid).2.trans cost.2
  have curved := (approx cov' nl rfl pd hd d.big (by linarith : H.s ≤ -1)
    (by linarith : H.s + 2 ≤ H.r) d.move P.horiz.grid P.h.grid).1.trans cost.1
  obtain ⟨g, mg, ig, hor, vert⟩ := lines cov' nl pd hs .vertical
  have line : B₁ * E ≤ B * X := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left ce b₁.le, mul_pos b₂ px]
  have flow : B₂ * E ≤ B * X := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left ce b₂.le, mul_pos b₁ px]
  exact finite_lower h d nl pd hd dw sx side gap ne ce rfl P cov' pC pr pn pa pv sl pass
    (select hl far cov') rfl rfl rfl pair straight curved mg
      (ig.trans (ENNReal.ofReal_le_ofReal line))
    hor vert ((flux cov' nl pd hs .vertical).trans (ENNReal.ofReal_le_ofReal flow))

end SquarePacking.SquareCovering.Sharp
