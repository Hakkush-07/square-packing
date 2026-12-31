module

public import SquarePacking.SquareCovering.Sharp.FieldScale
public import SquarePacking.SquareCovering.Sharp.SpanError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Order of choices for the lower coefficient -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

def sizeFactor (s u : ℝ) := 4 * s / u ^ 2

structure Thresholds (q s c u M T l w B f : ℝ) : Prop where
  pos : 0 < q
  small : q ≤ 1
  slack : 0 < s
  energy : s ≤ q / 10000
  column : 0 < c
  trim : 0 < u
  cap : 100 < M
  width : c * 20 / M ≤ q / 10000
  tilt : 0 < T
  rows : 60 * transportFactor / T ≤ s / (4 * M ^ 2)
  step : 0 < l
  short : l * 100 ≤ 1 / 4
  tol : 0 < w
  fine : w ≤ q / 10000000
  ratio : w ≤ s / (4 * M ^ 2)
  lines : 0 < B
  floor : 0 < f
  tiny : 80 * f * (diskArea 200).toReal ≤ w
  error : remainder M u B T (sizeFactor s u) l w ≤ q / 100

variable {q s c u M T l w B f : ℝ}

theorem Thresholds.size (h : Thresholds q s c u M T l w B f) : 0 < sizeFactor s u := by
  have := h.slack
  have hu := h.trim
  unfold sizeFactor
  positivity

theorem Thresholds.remainder_nonneg (h : Thresholds q s c u M T l w B f) :
    0 ≤ remainder M u B T (sizeFactor s u) l w := by
  have := h.size
  have hu := h.trim
  have hm : 0 < M := lt_trans (by norm_num) h.cap
  have ht := h.tilt
  have hl := h.step
  have hw := h.tol
  have hb := h.lines
  unfold remainder spanFactor jumpFactor priceFactor maskFactor
  positivity

private theorem tiny_product {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (c : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ a ∧ c * r ≤ b := by
  obtain ⟨r, pr, hr⟩ := exists_between (lt_min pa
    (show 0 < b / (|c|+1) by positivity))
  obtain ⟨ra, rb⟩ := lt_min_iff.mp hr
  rw [lt_div_iff₀ (by positivity)] at rb
  exact ⟨r, pr, ra.le, by nlinarith [le_abs_self c]⟩

theorem thresholds (pq : 0 < q) (sq : q ≤ 1) (ps : 0 < s) (ss : s ≤ q / 10000)
    (pc : 0 < c) (pu : 0 < u) (pb : 0 < B) :
    ∃ M T l w f : ℝ, Thresholds q s c u M T l w B f := by
  obtain ⟨M, big⟩ := exists_gt (max 100 (c * 20 / (q / 10000)))
  obtain ⟨cap, m⟩ := max_lt_iff.mp big
  have pm : 0 < M := by linarith
  obtain ⟨T, t⟩ := exists_gt (max 0 (60 * transportFactor / (s / (4 * M ^ 2))))
  obtain ⟨pt, rows⟩ := max_lt_iff.mp t
  have width : c * 20 / M ≤ q / 10000 := by
    rw [div_le_iff₀ pm, mul_comm _ M]; exact ((div_lt_iff₀ (by positivity)).mp m).le
  have fit : 60 * transportFactor / T ≤ s / (4 * M ^ 2) := by
    rw [div_le_iff₀ pt, mul_comm _ T]; exact ((div_lt_iff₀ (by positivity)).mp rows).le
  obtain ⟨l, pl, sl, fee⟩ := tiny_product (by norm_num : (0:ℝ) < 1 / 400)
    (show 0 < q / 200 by positivity) (4 * 100 * T * 18 * B)
  obtain ⟨w, pw, sw, err⟩ := tiny_product
      (show 0 < min (q / 10000000) (s / (4 * M ^ 2)) by positivity)
    (show 0 < q / 200 by positivity) (spanFactor M u B T (sizeFactor s u) l)
  obtain ⟨f, pf, _, floor⟩ := tiny_product one_pos pw (80 * (diskArea 200).toReal)
  exact ⟨M, T, l, w, f, pq, sq, ps, ss, pc, pu, cap, width, pt, fit, pl, by linarith, pw,
    (le_min_iff.mp sw).1, (le_min_iff.mp sw).2, pb, pf, by linarith only [floor],
    by unfold remainder; linarith only [fee, err]⟩

end SquarePacking.SquareCovering.Sharp
