module

public import SquarePacking.Deficiency.PhysicalWindows.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Taking the area losses below a prescribed tolerance -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

/-- A smooth kernel supported strictly inside the cell, with essentially
the full mass. The same taper parameter controls the long cells. -/
theorem smooth_weight {γ : ℝ} (pg : 0 < γ) (narrow : γ ≤ 1 / 10) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ (∀ z, w z ∈ Icc 0 1) ∧
      (∀ z ∉ Icc γ (1 - γ), w z = 0) ∧ 1 - 5 * γ ≤ ∫ z, w z := by
  let f : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - 2 * γ, 1 / 2 - γ, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, fun _ => ⟨f.nonneg, f.le_one⟩, ?_, ?_⟩
  · intro z hz
    apply f.zero_of_le_dist
    rw [Real.dist_eq]
    change 1 / 2 - γ ≤ _
    exact le_of_not_gt fun lt => hz ⟨by linarith [(abs_lt.mp lt).1],
      by linarith [(abs_lt.mp lt).2]⟩
  have full : EqOn f (fun _ => (1 : ℝ)) (Icc (2 * γ) (1 - 2 * γ)) := by
    intro x hx
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact abs_le.mpr ⟨by change -(1 / 2 - 2 * γ) ≤ _; linarith [hx.1],
      by change _ ≤ 1 / 2 - 2 * γ; linarith [hx.2]⟩
  apply le_trans _ (setIntegral_le_integral (s := Icc (2 * γ) (1 - 2 * γ))
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (ae_of_all _ fun _ => f.nonneg))
  rw [setIntegral_congr_fun measurableSet_Icc full, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc, mul_one]
  exact le_sup_of_le_left (by linarith)

theorem taper {ε : ℝ} (pe : 0 < ε) :
    ∃ γ > (0 : ℝ), γ ≤ 1 / 10 ∧ 4 + ε / 2 ≤ (1 - 5 * γ) * (4 + ε) := by
  refine ⟨ε / (10 * (4 + ε)), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  apply le_of_eq
  field_simp
  ring

/-- Fix the largest cap factor k first. All smaller caps use the
same auxiliary parameters, and the penalty divisor may grow further. -/
theorem prices {k Z B ε γ : ℝ} (pk : 0 < k) (pz : 0 < Z) (pb : 0 < B) (pe : 0 < ε)
    (margin : 4 + ε / 2 ≤ (1 - 5 * γ) * (4 + ε)) :
    ∃ (q : ℕ) (p N M₀ : ℝ), 0 < q ∧ 0 < p ∧ 0 < N ∧ 0 < M₀ ∧
    ∀ M ≥ M₀, 2 * (2 + ε / 16 + fee p k N B M * densityFactor +
      2 * Z * densityFactor / q) ≤ (1 - 5 * γ) * (4 + ε) := by
  have nd := density_nn
  let p := ε / (64 * (1 + densityFactor))
  have pp : 0 < p := by unfold p; positivity
  have cost : p * (64 * (1 + densityFactor)) ≤ ε := (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨q, big⟩ := exists_nat_gt (32 * Z * densityFactor / ε)
  have pq : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) big
  refine ⟨q, p, k / p, B / p, by exact_mod_cast pq, pp, by positivity, by positivity, ?_⟩
  intro M large
  have pm := lt_of_lt_of_le (by positivity : 0 < B / p) large
  have div : B / M ≤ p := (div_le_iff₀ pm).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ pp).mp large)
  have eq : k / (k / p) = p := by field_simp
  have fee' : fee p k (k / p) B M ≤ 4 * p := by unfold fee; rw [eq]; linarith
  have endCost : 2 * Z * densityFactor / q ≤ ε / 16 := by
    rw [div_le_iff₀ pq]
    linarith [(div_lt_iff₀ pe).mp big]
  exact le_trans (by linarith only [cost, pp, pe, endCost,
    mul_le_mul_of_nonneg_right fee' nd]) margin

end SquarePacking.Deficiency.PhysicalWindows
