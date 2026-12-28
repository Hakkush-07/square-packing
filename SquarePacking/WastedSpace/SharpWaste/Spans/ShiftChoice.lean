module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaledCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parameter order for the shifted paths

The peak cutoff is fixed first. The common shift controls the
small-angle split and allows the floor and the trace accuracy
to be chosen before the board size.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

theorem stages_ready {ε s : ℝ} (pe : 0 < ε) (ps : 0 < s) (B M : ℝ) :
    ∀ᶠ j : ℕ in atTop, 10 ≤ (j : ℝ) ∧ B ≤ (j : ℝ) ∧
      (j : ℝ)⁻¹ ^ 4 ≤ s ∧ 4 * (j : ℝ)⁻¹ ^ 4 ≤ s ^ 2 / 4 ∧
      2 * (j : ℝ)⁻¹ ^ 4 * (diskArea 200).toReal * M ≤ ε / 8 := by
  have grow : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp grow
  have h := inv.pow 4
  have a := h.const_mul 4
  have b := ((h.const_mul 2).mul_const (diskArea 200).toReal).mul_const M
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero,zero_mul] at h a b
  filter_upwards [grow.eventually (eventually_ge_atTop 10),grow.eventually (eventually_ge_atTop B),
    h.eventually (gt_mem_nhds ps),a.eventually (gt_mem_nhds
      (by positivity : 0 < s ^ 2 / 4)),b.eventually (gt_mem_nhds
      (by positivity : 0 < ε / 8))] with j hj hb u v w
  exact ⟨hj,hb,le_of_lt u,le_of_lt v,le_of_lt w⟩

theorem shift_accuracy {s t ξ : ℝ} (ps : 0 < s) (pt : 0 < t)
    (floor : 4 * ξ ≤ s ^ 2 / 4) (F N : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ t ∧ 3 * α ≤ 2 * s ∧ ∀ᶠ x : ℝ in atTop,
      comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6) ≤ s * (s * (1 / x ^ 6)) := by
  let b := 2 + 2 * 192 * 18 * (1 + 12 * Real.pi)
  have pb : 0 < b := by unfold b; positivity
  let α := min t (min (s / 2) (s ^ 2 / 4 / b))
  have small := (min_le_right t (min (s / 2) (s ^ 2 / 4 / b))).trans (min_le_left ..)
  have cut : α * b ≤ s ^ 2 / 4 := (le_div_iff₀ pb).mp
    ((min_le_right ..).trans (min_le_right ..))
  refine ⟨α,lt_min pt (lt_min (by positivity) (by positivity)),min_le_left ..,
    by change α ≤ s / 2 at small; linarith,?_⟩
  have lim : Tendsto (fun x : ℝ => 4 * F * N / x ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  filter_upwards [lim.eventually (gt_mem_nhds
    (by positivity : 0 < s ^ 2 / (2 * 2 * 192)))] with x h
  rw [comparisonSlack,← mul_assoc s s]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change 4 * F * N / x ^ 2 < _ at h
  unfold slopeLoss
  unfold b at cut
  linarith only [h,floor,cut]

theorem small_phase (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, phaseFee x (B / x ^ 6) ≤ 1 / 2 := by
  have a : Tendsto (fun x : ℝ => B / x ^ 6) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have b : Tendsto (fun x : ℝ => 1 / x ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have h := (a.const_mul 4).add b
  rw [mul_zero,add_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num))

end SquarePacking.WastedSpace.SharpWaste.Spans
