module

public import SquarePacking.Deficiency.PhysicalWindows.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One large-scale threshold for both kinds of windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

/-- The launch constants which do not depend on the scale. -/
structure Controls (K J A ρ γ D : ℝ) : Prop where
  price : 2 ≤ D
  weight : 3 / γ ≤ D
  seed : K ≤ D
  localBound : J ≤ D
  phase : A ≤ D
  run : rowError K ρ ≤ D

theorem controls (K J A ρ γ : ℝ) : ∃ D > (0 : ℝ), Controls K J A ρ γ D := by
  let D := max 2 (max (3 / γ) (max K (max J (max A (rowError K ρ)))))
  refine ⟨D, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left ..),
    ⟨le_max_left .., ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [D, le_max_iff]

structure Sizes (K J A ρ ξ D h γ β W δ η U H b B N C e : ℝ) (q : ℕ) : Prop where
  launch : Spans.Launch K J A ρ ξ D h γ β W δ
  angle : δ ≤ slopeCutoffAngle
  small : δ ≤ ρ * η
  wide : 24 ≤ U
  margin : 22 ≤ γ * U
  space : 2 * β ≤ U
  duration : 5 ≤ H
  steps : 3 * (q : ℝ) ≤ H
  cap : δ ≤ e
  relative : b ≤ e * δ
  gap : C * (N * b) ≤ 12
  slope : B / U ≤ e
  inverse : 1 / U ≤ e

theorem thresholds {K J A ρ ξ D h γ η B N C e : ℝ} (q : ℕ)
    (g : Controls K J A ρ γ D) (pg : 0 < γ) (narrow : γ ≤ 1 / 10)
    (pr : 0 < ρ) (pt : 0 < η) (px : 0 < ξ) (ph : 0 < h) (pc : 0 < C) (pn : 0 < N)
    (pe : 0 < e) :
    ∃ a T : ℝ, 0 < a ∧ 0 < T ∧ ∀ {δ W U H b β : ℝ},
    0 < δ → δ ≤ a → T ≤ W → T ≤ U → T ≤ H → b ≤ a * δ → β ≤ a * δ →
    Sizes K J A ρ ξ D h γ β W δ η U H b B N C e q := by
  have angle : 0 < slopeCutoffAngle := by unfold slopeCutoffAngle; positivity
  let a := min 1 (min e (min h (min slopeCutoffAngle (min (ρ * η) (1 / (C * N))))))
  let T := max 24 (max (22 / γ) (max (3 / (h * γ)) (max (B / e) (max (1 / e) (3 * q)))))
  have pa : 0 < a := by unfold a; positivity
  have sz : 24 ≤ T := le_max_left ..
  have pT : 0 < T := by linarith
  refine ⟨a, T, pa, pT, ?_⟩
  intro δ W U H b β hp ha pw pu dur bb sb
  have basic : a ≤ 1 ∧ a ≤ e ∧ a ≤ h ∧ a ≤ slopeCutoffAngle ∧ a ≤ ρ * η ∧
      a ≤ 1 / (C * N) := by simp [a, min_le_iff]
  obtain ⟨one, e', h', angle', trim, budget⟩ := basic
  have large : 22 / γ ≤ T ∧ 3 / (h * γ) ≤ T ∧ B / e ≤ T ∧ 1 / e ≤ T ∧
      3 * (q : ℝ) ≤ T := by simp [T, le_max_iff]
  obtain ⟨taper, slow, slope, inv, steps⟩ := large
  have w : 22 ≤ γ * W := by rw [mul_comm]; exact (div_le_iff₀ pg).mp (taper.trans pw)
  have sa := sb.trans (mul_le_of_le_one_right pa.le (ha.trans one))
  have ba := bb.trans (mul_le_of_le_one_right pa.le (ha.trans one))
  have cost := (le_div_iff₀ (mul_pos pc pn)).mp (ba.trans budget)
  have run := (div_le_iff₀ (mul_pos ph pg)).mp (slow.trans pw)
  have u := pT.trans_le pu
  exact ⟨⟨pg, narrow, pT.trans_le pw, by linarith, by linarith only [run],
    by linarith, g.price, g.weight, g.seed, g.localBound, g.phase, g.run, ph, ha.trans h',
    sb.trans (mul_le_mul_of_nonneg_right h' hp.le), px.le⟩, ha.trans angle', ha.trans trim,
    sz.trans pu, by rw [mul_comm]; exact (div_le_iff₀ pg).mp (taper.trans pu),
    by linarith, by linarith, steps.trans dur, ha.trans e',
    bb.trans (mul_le_mul_of_nonneg_right e' hp.le), by linarith only [cost],
    (div_le_iff₀ u).mpr (by rw [mul_comm]; exact (div_le_iff₀ pe).mp (slope.trans pu)),
    (div_le_iff₀ u).mpr (by rw [mul_comm]; exact (div_le_iff₀ pe).mp (inv.trans pu))⟩

end SquarePacking.Deficiency.PhysicalWindows
