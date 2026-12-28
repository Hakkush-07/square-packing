module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the block length and the low phase tolerance -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint FourAngles
open scoped Topology

/-- The comparison involves only the optimizer and the width of the strip.
In particular the block length can be fixed before any sampling. -/
theorem choose_block {a S : ℝ} (pa : 0 < a) (ps : 0 < S) :
    ∃ D : ℕ, 0 < D ∧ let b := 1 / (D : ℝ)
      b ≤ 1 / 128 ∧ (256 * S + 1) * b ^ 2 ≤ 1 ∧ b ≤ a ∧
      12288 * (52 + 2040 * S + 156 / a + 2 * π * (11 + 540 * S)) * b < S / 64 := by
  have small : Tendsto (fun D : ℕ => 1 / (D : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let C := 12288 * (52 + 2040 * S + 156 / a + 2 * π * (11 + 540 * S))
  have square := (small.pow 2).const_mul (256 * S + 1)
  have cost := small.const_mul C
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at square
  rw [mul_zero] at cost
  exact (show ∀ᶠ D : ℕ in atTop, _ from
    (eventually_gt_atTop 0).and
      ((small.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128))).and
      ((square.eventually (ge_mem_nhds zero_lt_one)).and
        ((small.eventually (ge_mem_nhds pa)).and (cost.eventually
          (gt_mem_nhds (by positivity : 0 < S / 64))))))).exists

/-- The stride absorbs the clock mesh and the term dη. Only the two
inverse powers of the board scale have to be made small afterwards. -/
theorem low_price_choice {a S b : ℝ} (pa : 0 < a) (ps : 0 < S) (pb : 0 < b) :
    ∃ ε > (0 : ℝ), ∀ d : ℕ, 0 < d → ∀ᶠ stride : ℕ in atTop,
      let m := stride * d
      let η := 10 * (S + 1) / (m : ℝ)
      η ≤ b ∧ 1 / (m * a) ≤ b ∧ ∀ᶠ x : ℝ in atTop, ∀ τ ≤ 1 / (m * a),
        lowPrice a (128 * S + 1) ε (η + 2 * τ) x d ≤ b := by
  let ε := b * a / (80 * √(2 * a))
  have eps : 20 * √(2 * a) * ε / a = b / 4 := by unfold ε; field_simp; ring
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro d pd
  let A := 128 * S + 1
  have grow : Tendsto (fun i : ℕ => ((i * d : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.cast_le.mpr (Nat.le_mul_of_pos_right i pd))
      tendsto_natCast_atTop_atTop
  have mesh : Tendsto (fun i : ℕ => 10 * (S + 1) / ((i * d : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have step : Tendsto (fun i : ℕ => 1 / (((i * d : ℕ) : ℝ) * a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grow.atTop_mul_const pa)
  have fee := (mesh.add (step.const_mul 2)).const_mul (1536 * a * (4 * a * A * d))
  simp only [mul_zero,add_zero] at fee
  filter_upwards [mesh.eventually (ge_mem_nhds pb),step.eventually (ge_mem_nhds pb),
    fee.eventually (ge_mem_nhds (by positivity : 0 < b / 4))] with stride hη ht hm
  refine ⟨hη,ht,?_⟩
  have first : Tendsto (fun x : ℝ => 512 * a ^ 2 * A * d / x ^ 6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have second : Tendsto (fun x : ℝ => 1 / x ^ 12) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have last := (first.add second).const_mul (1536 * a)
  rw [add_zero,mul_zero] at last
  filter_upwards [last.eventually (ge_mem_nhds (by positivity : 0 < b / 2))] with x hx
  intro τ bound
  have paid := mul_le_mul_of_nonneg_left bound
    (show 0 ≤ 1536 * a * (4 * a * A * d) * 2 by unfold A; positivity)
  unfold lowPrice
  rw [eps]
  unfold A at paid hm hx
  linarith only [paid,hm,hx]

end SquarePacking.WastedSpace.SharpWaste.Gap
