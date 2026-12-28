module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Converting the packing scale to the mesh allowances -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

namespace GridScale

variable {a S ρ e x τ p l u σ e' : ℝ} {g k m : ℕ}
    (grid : GridScale a S ρ g k m)

include grid

theorem thin (ps : 0 < S) : 4 * (10 * (S + 1) / m) ≤ ρ * S := by
  have pm := grid.period
  linarith only [grid.width,show 0 ≤ 10 * (S + 1) / m by positivity,
    show 0 ≤ (g : ℝ) * (10 * (S + 1) / m) by positivity]

theorem coverage (pa : 0 < a) (ps : 0 < S) (px : 1 ≤ x)
    (acc : GridAccuracy a S ρ e g k m) (se : σ ≤ e') (le : e' ≤ e)
    (span : |(u - l) / x ^ 24 - S| ≤ σ)
    (large : 3 * (g * (k / (m : ℝ))) / (ρ * S * a) ≤ x) :
    let H := 10 * (S + 1) / m * x ^ 24
    CoverageScale (S * x ^ 24) l u (g * (k * (x ^ 12 / (m * a))))
      (sampleLoss g k e' x H H) ρ := by
  have pk := grid.stride
  have pm := grid.period
  have pe := acc.positive
  have loss := (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)).trans acc.loss
  have step : e ≤ k * e := le_mul_of_one_le_left pe.le (by exact_mod_cast pk)
  exact mesh_coverage pa ps (zero_lt_one.trans_le px) grid.blocks pk pm
    (lt_of_lt_of_le (by positivity) grid.fine) grid.small (by positivity) span
    (se.trans (le.trans (step.trans acc.loss))) loss grid.width
    (large.trans (le_self_pow₀ px (by decide : 12 ≠ 0)))

theorem variation (pa : 0 < a) (ps : 0 < S) (px : 1 ≤ x)
    (acc : GridAccuracy a S ρ e g k m) (le : e' ≤ e)
    (time : τ ∈ Ioc 0 (e / (m * a))) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (angle : (1 - cos p) * (x ^ 12 / (m * a)) ≤ (1 / m) * (1 + 1 / m)) :
    let η := 10 * (S + 1) / m
    VariationScale p S x η (η * x ^ 24) (τ * x ^ 12) (η * x ^ 24)
      (k / (m : ℝ)) (k * e') (g * (k / (m : ℝ))) (a / x ^ 12 * (S * x ^ 24)) ρ := by
  intro η
  have pk := grid.stride
  have pm := grid.period
  have pos := zero_lt_one.trans_le px
  have sp : 1 / (m : ℝ) ≤ ρ :=
    (div_le_div_of_nonneg_right (by exact_mod_cast pk : (1 : ℝ) ≤ k)
      (Nat.cast_nonneg m)).trans grid.fine
  have small : τ ≤ η := by
    apply time.2.trans
    apply (div_le_div_of_nonneg_right acc.reading (by positivity : 0 ≤ m * a)).trans
    unfold η
    field_simp
    linarith
  have rate : (1 - cos p) * x ^ 12 ≤ (1 + ρ) * a := by
    have h := angle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl sp)
      (by positivity : 0 ≤ (1 : ℝ) / m))
    field_simp at h
    linarith only [h]
  exact mesh_scale pa ps px (by unfold η; positivity) time.1.le (by positivity)
    grid.fine grid.small grid.slack pp tilt rate small (grid.thin ps) grid.correction
    ((mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)).trans acc.noise)

end GridScale

end SquarePacking.WastedSpace.SharpWaste.Gap
