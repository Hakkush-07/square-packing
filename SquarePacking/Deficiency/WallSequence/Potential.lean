module

public import SquarePacking.Deficiency.WallSequence.Orders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A return depth independent of the interval width -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open Filter

namespace Price

variable {E ω α : ℕ → ℝ} (p : ∀ k, 0 < E k) (grow : Tendsto E atTop atTop)
    (shrink : Tendsto ω atTop (𝓝 0)) (fit : Tendsto α atTop (𝓝 0))

/-- This exponent is below 2/3, so the returns fit. It is above
2/3 − 1/24, so averaging absorbs the two growing price constants. -/
def depth (x : ℝ) := x ^ (31 / 48 : ℝ)

def potential (x : ℝ) :=
  let P := x ^ (1 / 24 : ℝ)
  let e := x ^ (-1 / 3 : ℝ)
  let v := x ^ (-1 / 8 : ℝ)
  let U := x ^ (1 / 9 : ℝ)
  (P * U * x + (P / e) * (16 * x ^ (11 / 2 : ℝ) / x ^ 4 + P * x ^ 2 * v)) /
    (2 * depth x)

include p grow in
theorem potential_limit : At E (fun k => potential (E k)) 240 0 := by
  have slow := At.power p 6 (r := 1 / 24) (by norm_num)
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have v := At.power p (-18) (r := -1 / 8) (by norm_num)
  have U := At.power p 16 (r := 1 / 9) (by norm_num)
  have cnt := At.power p 792 (r := 11 / 2) (by norm_num)
  have dep := At.power p 93 (r := 31 / 48) (by norm_num)
  have tr := (slow.mul U p).mul (At.full p) p
  have tile := (cnt.scale 16).div ((At.full p).four p) p (by norm_num)
  have bulk := (slow.mul ((At.full p).sq p) p).mul v p
  have sum := (tile.raise grow 276 (by decide)).add bulk
  have cost := (slow.div e p one_ne_zero).mul sum p
  have tot := (tr.raise grow 330 (by decide)).add cost
  exact (tot.div (dep.scale 2) p (by norm_num)).raise grow 240 (by decide)

def reach (s x : ℝ) :=
  let h := s ^ 4 / (x ^ (-1 / 3 : ℝ)) ^ 2
  (depth x + 2) * h

include p grow in
theorem reach_limit (s : ℝ) : At E (fun k => reach s (E k)) 192 0 := by
  have dep := At.power p 93 (r := 31 / 48) (by norm_num)
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have h := (At.const E (s ^ 4)).div (e.sq p) p (by norm_num)
  exact ((dep.add ((At.const E 2).raise grow 93 (by decide))).mul h p).raise grow 192 (by decide)

/-- The time translation and both transverse displacements. F bounds
the flux integral per unit of waste. -/
def movement (s F x : ℝ) :=
  let P := x ^ (1 / 24 : ℝ)
  let e := x ^ (-1 / 3 : ℝ)
  let δ := x ^ (-1 / 12 : ℝ)
  let u := x ^ (-1 / 6 : ℝ)
  let U := x ^ (1 / 9 : ℝ)
  let h := s ^ 4 / e ^ 2
  let cap := 2 * (1 / s ^ 2) * e
  (P * U * x + cap * (h * (F * x))) +
    (2 * (2 * δ * h) + 2 * (2 * (1 / e ^ 2 * u))) * (P * x)

include p grow in
theorem movement_limit (s F : ℝ) : At E (fun k => movement s F (E k)) 240 0 := by
  have x := At.full p
  have slow := At.power p 6 (r := 1 / 24) (by norm_num)
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have δ := At.power p (-12) (r := -1 / 12) (by norm_num)
  have u := At.power p (-24) (r := -1 / 6) (by norm_num)
  have U := At.power p 16 (r := 1 / 9) (by norm_num)
  have h := (At.const E (s ^ 4)).div (e.sq p) p (by norm_num)
  have cap := e.scale (2 * (1 / s ^ 2))
  have first := ((δ.scale 2).mul h p).scale 2
  have second := ((((At.const E 1).div (e.sq p) p (by norm_num)).mul u p).scale 2).scale 2
  have dist := (first.add (second.raise grow 84 (by decide))).mul (slow.mul x p) p
  have tr := (slow.mul U p).mul x p
  have flux := cap.mul (h.mul (x.scale F) p) p
  have all := ((tr.raise grow 240 (by decide)).add (flux.raise grow 240 (by decide))).add
    (dist.raise grow 240 (by decide))
  simp only [add_zero] at all
  exact all

end Price

end SquarePacking.Deficiency.WallSequence
