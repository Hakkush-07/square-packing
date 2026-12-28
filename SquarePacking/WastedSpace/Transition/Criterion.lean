module

public import SquarePacking.WastedSpace.Transition.ClearedSlits
public import SquarePacking.WastedSpace.Transition.Limits
public import SquarePacking.WastedSpace.Transition.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reducing the critical limit to simultaneous geometric estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter FourAngles
open scoped Topology

/-- The bulk and the sum of both span costs in one direction. All three
quantities are dimensionless. A strict threshold permits a small positive
allowance in the bulk term. -/
structure Spans (p B T : ℝ) : Prop where
  fraction : p ∈ Icc (0 : ℝ) 1
  bulk : 0 ≤ B
  cost : 0 ≤ T
  compare : ∀ s : ℝ, 0 < s → B < 2 * p * s → 16 * Real.sqrt 2 / (Real.sqrt s) ^ 3 ≤ T

/-- Costs in units of twice the normalized waste. The slit contribution
and both angular estimates refer to the same physical fractions. -/
structure Estimate {k n : ℕ} {r : ℝ} (P : Packing (Fin n) (k + r) (k + r)) (ε : ℝ) where
  B : ℝ
  T : ℝ
  U : ℝ
  V : ℝ
  horizontal : Spans (fraction P .horizontal) B T
  vertical : Spans (fraction P .vertical) U V
  slits : r * k * (2 - (fraction P .horizontal + fraction P .vertical)) ≤
    volume.real (slitReserve P) + ε * (k : ℝ) ^ (3 / 5 : ℝ)
  outside : AboveInt.nonSlitWaste P r ≤ P.waste - volume.real (slitReserve P)
  budget : B + T + U + V ≤
    2 * ((P.waste - volume.real (slitReserve P)) / (k : ℝ) ^ (3 / 5 : ℝ) + ε)

/-- Finite mixed lower bound. The same reserve occurs in the two accounts.
The linear consequence retains enough stability to bound the remainder. -/
theorem mixed {k n : ℕ} {r ε : ℝ} {P : Packing (Fin n) (k + r) (k + r)}
    (hk : 1 ≤ k) (hr : 0 ≤ r) (h : Estimate P ε) :
    let w := P.waste / (k : ℝ) ^ (3 / 5 : ℝ)
    let c := r * (k : ℝ) ^ (2 / 5 : ℝ)
    let p := fraction P .horizontal
    let q := fraction P .vertical
    c * (2 - (p + q)) + sideCoefficient * (p ^ (3 / 5 : ℝ) + q ^ (3 / 5 : ℝ)) ≤
        w + 2 * ε ∧
    2 * min c sideCoefficient ≤ w + 2 * ε ∧
    (c < sideCoefficient → w ≤ 2 * c + ε →
      (sideCoefficient - c) * (AboveInt.nonSlitWaste P r / (k : ℝ) ^ (3 / 5 : ℝ)) ≤
        (2 * sideCoefficient + c) * ε) := by
  intro w c p q
  let E := (k : ℝ) ^ (3 / 5 : ℝ)
  let s := volume.real (slitReserve P) / E
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ep : 0 < E := by unfold E; positivity
  have scaled : c * E = r * k := by
    unfold c E
    rw [mul_assoc, ← Real.rpow_add kp, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one]
  have slit : c * (2 - (p + q)) ≤ s + ε := by
    rw [← sub_le_iff_le_add]
    apply (le_div_iff₀ ep).mpr
    rw [sub_mul, mul_right_comm c, scaled]
    exact sub_le_iff_le_add.mpr h.slits
  have budget : h.B + h.T + h.U + h.V ≤ 2 * (w - s + ε) := by
    simpa only [sub_div] using h.budget
  have x := h.horizontal
  have y := h.vertical
  obtain ⟨sharp,linear⟩ := angular_bound x.fraction y.fraction x.bulk y.bulk x.cost y.cost
    x.compare y.compare budget
  obtain ⟨lower,stable⟩ := lower_and_remainder (show 0 ≤ c by unfold c; positivity)
    (add_nonneg x.fraction.1 y.fraction.1) (by linarith only [x.fraction.2,y.fraction.2] :
      p + q ≤ 2) slit linear
  refine ⟨by linarith only [slit,sharp], lower, fun gap grid => ?_⟩
  have ext := div_le_div_of_nonneg_right h.outside ep.le
  rw [sub_div] at ext
  exact (mul_le_mul_of_nonneg_left ext (sub_nonneg.mpr gap.le)).trans (stable gap grid)

/-- The remaining input concerns only packings strictly beating the grid.
The two span comparisons use the waste outside the fixed slit reserve. -/
def Supply (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ k in atTop, ∀ n : ℕ, k ^ 2 < n → ∀ P : Packing (Fin n) (k + r k) (k + r k),
    Nonempty (Estimate P ε)

theorem limits_of_supply {r : ℕ → ℝ} {c : ℝ} (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c))
    (supply : Supply r) :
    Tendsto (fun k => minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (2 * min c sideCoefficient)) ∧
    Tendsto (fun k => orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (2 * min c sideCoefficient)) := by
  apply limits_of_extra hr scale
  intro ε he
  have pos : 0 < ε / 4 := by positivity
  have lim := scale.min (tendsto_const_nhds (x := sideCoefficient))
  filter_upwards [eventually_ge_atTop 1, hr, supply _ pos,
    lim.eventually_const_le (sub_lt_self _ pos)] with k hk h offers close
  intro n hn P
  obtain ⟨w⟩ := offers n hn P
  have lower := (mixed hk h w).2.1
  linarith only [lower,close]

end SquarePacking.WastedSpace.Transition
