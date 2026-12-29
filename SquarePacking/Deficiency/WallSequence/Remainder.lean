module

public import SquarePacking.Deficiency.WallSequence.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform remainder on a fixed strip -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open Filter

namespace Price

variable {E ω α : ℕ → ℝ} (p : ∀ k, 0 < E k) (grow : Tendsto E atTop atTop)
    (shrink : Tendsto ω atTop (𝓝 0)) (fit : Tendsto α atTop (𝓝 0))

def phase (s K ρ θ x ω α : ℝ) :=
  let u := x ^ (-1 / 6 : ℝ)
  let e := x ^ (-1 / 3 : ℝ)
  let R := radius x
  4 * u * R + (4 / (2 - s ^ 4) *
    (((1 + 12 * Real.pi) * α + 4 * Real.pi * θ + (6 + 4 * Real.pi * K) * u) * (R * ρ) +
      2 * (ω * R + α * R + 3 * (α * R))) + 4 / e ^ 2)

include p grow shrink fit in
theorem phase_limit (s K ρ θ : ℝ) : At E (fun k => phase s K ρ θ (E k) (ω k) (α k)) 192
    (4 / (2 - s ^ 4) * (4 * Real.pi * θ * ρ)) := by
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have u := At.power p (-24) (r := -1 / 6) (by norm_num)
  have R := radius_order p
  have measured := (At.of_limit (E := E) fit).mul R p
  have widths := (((At.of_limit (E := E) shrink).mul R p).add measured).add (measured.scale 3)
  have left := ((At.of_limit (E := E) fit).scale (1 + 12 * Real.pi)).add
    (At.const E (4 * Real.pi * θ))
  have drift := left.add ((u.scale (6 + 4 * Real.pi * K)).raise grow 0 (by decide))
  have mid := ((drift.mul (R.right ρ) p).add (widths.scale 2)).scale (4 / (2 - s ^ 4))
  have tail := ((At.const E 4).div (e.sq p) p (by norm_num)).raise grow 192 (by decide)
  have all := (((u.scale 4).mul R p).raise grow 192 (by decide)).add (mid.add tail)
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul] at all
  exact all

def extra (s F V x ω : ℝ) :=
  let h := s ^ 4 / (x ^ (-1 / 3 : ℝ)) ^ 2
  4 * x ^ (-1 / 6 : ℝ) * (1 / 4 * (2 * (5 * (h * x)))) + jump s F V x ω

include p grow shrink in
theorem extra_limit (s F V : ℝ) : At E (fun k => extra s F V (E k) (ω k)) 240 0 := by
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have u := At.power p (-24) (r := -1 / 6) (by norm_num)
  have h := (At.const E (s ^ 4)).div (e.sq p) p (by norm_num)
  have pay := (((h.mul (At.full p) p).scale 5).scale 2).scale (1 / 4)
  have all := ((u.scale 4).mul pay p).raise grow 240 (by decide)
  have sum := all.add (jump_limit p grow shrink s F V)
  rw [add_zero] at sum
  exact sum

def low (s : ℝ) := Real.sqrt (8 * s ^ 2)
def upper (s : ℝ) := Real.sqrt (8 * (1 / s ^ 2))

/-- Use the whole range of eligible nonzero jumps. No selection of a
maximizing pair, or uniform lower bound on a nonzero slope, is needed. -/
def bound (s K F V B ρ θ x ω α : ℝ) :=
  let e := x ^ (-1 / 3 : ℝ)
  let h := s ^ 4 / e ^ 2
  let H := e / s ^ 2
  let w := 1 / s ^ 2 * s ^ 4
  32 / (low s * s ^ 4) *
    (w * (2 * (ω * radius x)) + w / (low s * e) * peak B x ω +
      (upper s * e / 8 + s ^ 2 * e / 2) * extra s F V x ω +
      2 * H ^ 3 * (12 * h * (V * x)) +
      H * pair B x ω + 1 / 4 * phase s K ρ θ x ω α)

def factor (s : ℝ) :=
  32 / (low s * s ^ 4) * (1 / 4 * (4 / (2 - s ^ 4) * (4 * Real.pi)))

include p grow shrink fit in
theorem bound_limit (s K F V B ρ θ : ℝ) (ps : 0 < s) :
    At E (fun k => bound s K F V B ρ θ (E k) (ω k) (α k)) 192 (factor s * θ * ρ) := by
  have e := At.power p (-48) (r := -1 / 3) (by norm_num)
  have h := (At.const E (s ^ 4)).div (e.sq p) p (by norm_num)
  have H := e.over (s ^ 2)
  let w := 1 / s ^ 2 * s ^ 4
  have loss := (((At.of_limit (E := E) shrink).mul (radius_order p) p).scale 2).scale w
  have pd : 0 < low s := by unfold low; positivity
  have high := ((At.const E w).div (e.scale (low s)) p (by positivity)).mul
    (peak_limit p grow shrink B) p
  have fee := (((e.scale (upper s)).over 8).add ((e.scale (s ^ 2)).over 2)).mul
    (extra_limit p grow shrink s F V) p
  have cube := (H.sq p).mul H p
  have coarse := ((cube.scale 2).mul ((h.scale 12).mul ((At.full p).scale V) p) p).raise
    grow 192 (by decide)
  have travel := H.mul (pair_limit p grow shrink B) p
  have first := (((loss.add high).add fee).add coarse).add travel
  have all := (first.add ((phase_limit p grow shrink fit s K ρ θ).scale (1 / 4))).scale
    (32 / (low s * s ^ 4))
  simp only [zero_mul, mul_zero, zero_add, add_zero] at all
  rw [show factor s * θ * ρ = 32 / (low s * s ^ 4) *
      (1 / 4 * (4 / (2 - s ^ 4) * (4 * Real.pi * θ * ρ))) by unfold factor; ring]
  unfold bound
  simp only [pow_succ _ 2]
  exact all

include p grow shrink fit in
theorem eventually_small {s θ ρ ε : ℝ} (ps : 0 < s) (K F V B : ℝ) (pr : 0 < ρ)
    (small : factor s * θ < ε) :
    ∀ᶠ k in atTop, bound s K F V B ρ θ (E k) (ω k) (α k) ≤ ε * (radius (E k) * ρ) := by
  have h := (bound_limit p grow shrink fit s K F V B ρ θ ps).div (radius_order p) p one_ne_zero
  have t : Tendsto (fun k => bound s K F V B ρ θ (E k) (ω k) (α k) / radius (E k))
      atTop (𝓝 (factor s * θ * ρ)) := by simpa [At] using h
  filter_upwards [t.eventually (ge_mem_nhds (mul_lt_mul_of_pos_right small pr))] with k hk
  have pk := p k
  have pos : 0 < radius (E k) := by unfold radius; positivity
  exact ((div_le_iff₀ pos).mp hk).trans_eq (by ring)

end Price

end SquarePacking.Deficiency.WallSequence
