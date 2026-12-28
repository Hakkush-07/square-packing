module

public import SquarePacking.WastedSpace.Row.Linear
public import SquarePacking.Finite.GridCutoffs
import Mathlib.Tactic.Linarith

/-! # The least starting grid for linear additions -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles GridCutoffs

/-- Least grid size from which every larger board satisfies the strict
side target. The set is nonempty for 0 < α < 2 and positive tolerance. -/
def startingGrid (α Δ : ℝ) : ℕ := sInf {K | belowFrom minimumSide α Δ K}

variable {α : ℝ}

theorem startingGrid_least (pa : 0 < α) (ha : α < 2) {Δ : ℝ} (pd : 0 < Δ) :
    IsLeast {K | belowFrom minimumSide α Δ K} (startingGrid α Δ) := by
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := (linear_limit pa ha).mul tiny
  rw [mul_zero] at lim
  have small : ∀ᶠ k in atTop, excess α k < Δ := by
    filter_upwards [lim.eventually_lt_const pd,eventually_ge_atTop 1] with k h hk
    have pk : 0 < (k : ℝ) := by exact_mod_cast hk
    simpa only [Function.comp_apply,mul_comm _ (excess α k),mul_assoc,← rpow_add pk,
      add_neg_cancel,rpow_zero,mul_one] using h
  obtain ⟨N,work⟩ := eventually_atTop.1 small
  have ok : belowFrom minimumSide α Δ N := by
    intro k hk
    exact (sub_lt_iff_lt_add'.mp (work k hk))
  exact ⟨Nat.sInf_mem ⟨N,ok⟩,fun _ h => Nat.sInf_le h⟩

theorem startingGrid_grows (pa : 0 < α) (ha : α < 2) :
    Tendsto (startingGrid α) (𝓝[>] 0) atTop := by
  have pc : 0 < sideCoefficient * (1 - α / 2) ^ (2 / 5 : ℝ) := by
    have : 0 < 1 - α / 2 := by linarith
    unfold sideCoefficient
    positivity
  refine tendsto_atTop.mpr fun N => ?_
  obtain ⟨k,high,positive⟩ := ((eventually_ge_atTop N).and
    ((linear_limit pa ha).eventually_const_lt pc)).exists
  have gap := pos_of_mul_pos_right positive (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds gap)]
    with Δ pos small
  by_contra! early
  have below := (startingGrid_least pa ha pos).1 k (early.le.trans high)
  exact (lt_irrefl Δ) (lt_trans small (sub_lt_iff_lt_add'.mpr below))

/-- The grid at the threshold works. Its immediate predecessor fails
because all later grids already work. No monotonicity of the excess
in k is needed. -/
theorem crossing (pa : 0 < α) (ha : α < 2) :
    Tendsto (fun Δ : ℝ => (startingGrid α Δ : ℝ) ^ (2 / 5 : ℝ) * Δ) (𝓝[>] 0)
      (𝓝 (sideCoefficient * (1 - α / 2) ^ (2 / 5 : ℝ))) := by
  have grow := startingGrid_grows pa ha
  have prev : Tendsto (fun Δ : ℝ => startingGrid α Δ - 1) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [grow.eventually (eventually_ge_atTop (n + 1))] with Δ hk
    omega
  have lim := linear_limit pa ha
  have tiny : Tendsto (fun Δ : ℝ => Δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have high := (lim.comp prev).add tiny
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim.comp grow) high ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Δ pos
    have ok := (startingGrid_least pa ha pos).1 (startingGrid α Δ) le_rfl
    exact mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.mpr ok).le (by positivity)
  filter_upwards [self_mem_nhdsWithin,grow.eventually (eventually_ge_atTop 1)] with Δ pos hk
  let K := startingGrid α Δ
  have pd : 0 < Δ := pos
  have least := startingGrid_least pa ha pd
  have fail : Δ ≤ excess α (K - 1) := by
    by_contra! cheap
    have prior : belowFrom minimumSide α Δ (K - 1) := by
      intro k h
      rcases h.eq_or_lt with eq | lt
      · subst k
        exact sub_lt_iff_lt_add'.mp cheap
      exact least.1 k (show K ≤ k by omega)
    have bad : K ≤ K - 1 := least.2 prior
    change 1 ≤ K at hk
    omega
  have step : (K : ℝ) ^ (2 / 5 : ℝ) ≤ (↑(K - 1) : ℝ) ^ (2 / 5 : ℝ) + 1 := by
    have step := rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) (K - 1)) zero_le_one
      (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
    rwa [one_rpow,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel hk,
      Nat.cast_one] at step
  change (K : ℝ) ^ (2 / 5 : ℝ) * Δ ≤
    (↑(K - 1) : ℝ) ^ (2 / 5 : ℝ) * excess α (K - 1) + Δ
  linarith only [mul_le_mul_of_nonneg_right step pd.le,mul_le_mul_of_nonneg_left fail
    (by positivity : 0 ≤ (↑(K - 1) : ℝ) ^ (2 / 5 : ℝ))]

theorem startingGrid_limit (pa : 0 < α) (ha : α < 2) :
    Tendsto (fun Δ : ℝ => (startingGrid α Δ : ℝ) * Δ ^ (5 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (sideCoefficient ^ (5 / 2 : ℝ) * (1 - α / 2))) := by
  have pc : 0 ≤ sideCoefficient := by unfold sideCoefficient; positivity
  have h : 0 ≤ 1 - α / 2 := by linarith
  have rate := (crossing pa ha).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 2))
  rw [mul_rpow pc (by positivity),← rpow_mul h,show (2 / 5 : ℝ) * (5 / 2) = 1 by norm_num,
    rpow_one] at rate
  apply rate.congr'
  filter_upwards [self_mem_nhdsWithin] with Δ pos
  have pd : 0 < Δ := pos
  rw [mul_rpow (by positivity) pd.le,← rpow_mul (Nat.cast_nonneg _),
    show (2 / 5 : ℝ) * (5 / 2) = 1 by norm_num,rpow_one]

end SquarePacking.WastedSpace.Row
