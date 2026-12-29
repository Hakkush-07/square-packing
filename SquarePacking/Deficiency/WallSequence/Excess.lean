module

public import SquarePacking.Deficiency.WallSequence.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The error from displacement and the high variations -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open Filter

namespace Price

variable {E ω α : ℕ → ℝ} (p : ∀ k, 0 < E k) (grow : Tendsto E atTop atTop)
    (shrink : Tendsto ω atTop (𝓝 0)) (fit : Tendsto α atTop (𝓝 0))

def radius (x : ℝ) := x / x ^ (-1 / 3 : ℝ)

include p in
theorem radius_order : At E (fun k => radius (E k)) 192 1 := by
  have t := (At.full p).div (At.power p (-48) (r := -1 / 3) (by norm_num)) p one_ne_zero
  rw [div_one] at t
  exact t

def sides (s F x : ℝ) :=
  let e := x ^ (-1 / 3 : ℝ)
  let δ := x ^ (-1 / 12 : ℝ)
  let h := s ^ 4 / e ^ 2
  let cap := 2 * (1 / s ^ 2) * e
  cap * (h * (F * x)) + cap * (2 * (2 * δ * h) * radius x)

include p grow in
theorem sides_limit (s F : ℝ) : At E (fun k => sides s F (E k)) 240 0 := by
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have δ := At.power p (-12) (r := -1 / 12) (by norm_num)
  have h := (At.const E (s ^ 4)).div (e.sq p) p (by norm_num)
  have cap := e.scale (2 * (1 / s ^ 2))
  have a := cap.mul (h.mul ((At.full p).scale F) p) p
  have b := cap.mul ((((δ.scale 2).mul h p).scale 2).mul (radius_order p) p) p
  have t := (a.raise grow 240 (by decide)).add (b.raise grow 240 (by decide))
  rw [add_zero] at t
  exact t

def jump (s F V x ω : ℝ) :=
  let e := x ^ (-1 / 3 : ℝ)
  let u := x ^ (-1 / 6 : ℝ)
  let h := s ^ 4 / e ^ 2
  let rate := (2 * ω + (1 / s ^ 2 + 1) * ω + ω) / s ^ 2
  (1 + 4 * u) * (3 / 2 * sides s F x + potential x + movement s F x) +
    (rate * (12 * h * (V * x)) + e / s ^ 2 * (ω * x ^ 2 + 10 * radius x))

include p grow shrink in
theorem jump_limit (s F V : ℝ) : At E (fun k => jump s F V (E k) (ω k)) 240 0 := by
  have x := At.full p
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have u := At.power p (-24) (r := -1 / 6) (by norm_num)
  have h := (At.const E (s ^ 4)).div (e.sq p) p (by norm_num)
  have w := At.of_limit (E := E) shrink
  have rate := (((w.scale 2).add (w.scale (1 / s ^ 2 + 1))).add w).over (s ^ 2)
  have diff := rate.mul ((h.scale 12).mul (x.scale V) p) p
  have cost := ((sides_limit p grow s F).scale (3 / 2)).add (potential_limit p grow)
  have first := ((At.const E 1).add ((u.scale 4).raise grow 0 (by decide))).mul
    (cost.add (movement_limit p grow s F)) p
  have omitted := (w.mul (x.sq p) p).add (((radius_order p).scale 10).raise grow 288 (by decide))
  have last := (e.over (s ^ 2)).mul omitted p
  have all := first.add (diff.add last)
  simp only [mul_zero, zero_mul, add_zero, zero_div] at all
  exact all

def peak (B x ω : ℝ) :=
  let u := x ^ (-1 / 6 : ℝ)
  x ^ (-1 / 2 : ℝ) * radius x + u * (1 / 2 * (5 * x)) + (1 + u) * (2 * ω * (B * x))

include p grow shrink in
theorem peak_limit (B : ℝ) : At E (fun k => peak B (E k) (ω k)) 144 0 := by
  have x := At.full p
  have μ := At.power p (-72) (r := -1 / 2) (by norm_num)
  have u := At.power p (-24) (r := -1 / 6) (by norm_num)
  have first := (μ.mul (radius_order p) p).raise grow 144 (by decide)
  have second := (u.mul ((x.scale 5).scale (1 / 2)) p).raise grow 144 (by decide)
  have w := At.of_limit (E := E) shrink
  have last := ((At.const E 1).add (u.raise grow 0 (by decide))).mul
    ((w.scale 2).mul (x.scale B) p) p
  have all := (first.add second).add last
  simp only [zero_mul, mul_zero, add_zero] at all
  exact all

def pair (B x ω : ℝ) :=
  let P := x ^ (1 / 24 : ℝ)
  let W := x ^ (1 / 8 : ℝ)
  let u := x ^ (-1 / 6 : ℝ)
  let e := x ^ (-1 / 3 : ℝ)
  ω * x / e ^ 2 + (1 + u) * ((2 * W + 2) * P * (B * x))

include p grow shrink in
theorem pair_limit (B : ℝ) : At E (fun k => pair B (E k) (ω k)) 240 0 := by
  have x := At.full p
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have u := At.power p (-24) (r := -1 / 6) (by norm_num)
  have P := At.power p 6 (r := 1 / 24) (by norm_num)
  have W := At.power p 18 (r := 1 / 8) (by norm_num)
  have a := ((At.of_limit (E := E) shrink).mul x p).div (e.sq p) p (by norm_num)
  have width := (W.scale 2).add ((At.const E 2).raise grow 18 (by decide))
  have b := ((At.const E 1).add (u.raise grow 0 (by decide))).mul
    ((width.mul P p).mul (x.scale B) p) p
  have all := a.add (b.raise grow 240 (by decide))
  simp only [zero_mul, zero_div, add_zero] at all
  exact all

end Price

end SquarePacking.Deficiency.WallSequence
