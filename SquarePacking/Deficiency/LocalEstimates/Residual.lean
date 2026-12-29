module

public import SquarePacking.Deficiency.LocalEstimates.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two endpoint errors on a physical section

Cap the residual at the diameter of the circle before changing variables.
The same charge covers failures of the low-tilt test and both endpoint
errors, even when the flow has large distortion.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

variable {v : Point → ℝ} {s r μ t : ℝ} {D : ℝ → ℝ}

/-- The section integral loses at most a factor four divided by μ. -/
theorem residual_cost (F : TransverseFlow v s) (cv : ContDiff ℝ 1 v)
    (ii : Integrable D) (nn : ∀ y, 0 ≤ D y)
    (jac : ∀ y, |F.jacobian t y - 1| ≤ D y) (pm : 0 < μ) (sm : μ ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (min 2 (2 * D (F.label (x, t)) / μ))) ≤
      ENNReal.ofReal (4 / μ * ∫ y, D y) := by
  rw [← F.lintegral_section cv t, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ nn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [F.label_position, ← ENNReal.ofReal_mul (F.jacobian_pos _ _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have j := (abs_le.mp (jac y)).2
  have n := nn y
  by_cases h : D y ≤ μ
  · apply (mul_le_mul (show F.jacobian t y ≤ 2 by linarith)
      (min_le_right _ (2 * D y / μ)) (le_min (by norm_num) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    ring
  apply (mul_le_mul_of_nonneg_left (min_le_left ..) (F.jacobian_pos t y).le).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ pm]
  nlinarith [mul_le_mul_of_nonneg_left sm n, mul_le_mul_of_nonneg_right j pm.le]

private theorem two_ends {a b c : ℂ} {p q k w : ℝ}
    (nb : ‖b‖ = 1) (aerr : ‖a * gridPhase p - c‖ ≤ w)
    (berr : ‖b * gridPhase q - c‖ ≤ w) :
    ‖a - b * gridPhase k‖ ≤ 2 * w + 2 * Real.pi * |q - p - k| := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (b * gridPhase (q - p)) _).trans
  apply add_le_add
  · rw [← mul_one ‖_ - _‖, ← norm_gridPhase p, ← norm_mul, sub_mul, mul_assoc,
      ← gridPhase_add, sub_add_cancel]
    apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    rw [norm_sub_rev c, two_mul]
    exact add_le_add aerr berr
  rw [← mul_sub, norm_mul, nb, one_mul]
  exact norm_gridPhase_sub_le _ _

theorem circle_cost {a b : ℂ} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (u : ℝ) :
    ENNReal.ofReal ‖a - b * gridPhase u‖ ≤ ENNReal.ofReal 2 :=
  ENNReal.ofReal_le_ofReal ((norm_sub_le ..).trans_eq
    (by rw [norm_mul, na, nb, norm_gridPhase]; norm_num))

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {d : TransportDirection}

/-- Compare an observed phase to the phase at any other section on its
path, using only the quadratic integral on the straight line through x. -/
theorem section_comparison
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (pm : 0 < μ) (cut : μ ≤ δ / 2)
    (F : TransverseFlow v s) (budget : EntryBudget tile δ d F r D)
    (ht : t ∈ Icc s r) (x : ℝ) {u : ℝ} (hu : u ∈ Icc s r)
    (line : ∀ a, let p := d.physical (x, a)
      ‖capField tile δ p‖ = |signedField tile δ p| ∧ ‖capField tile δ p‖ ≤ μ)
    {A : ℝ≥0∞} (drift : let y := F.label (x, t)
      let f := traceLine tile δ d
      (∫⁻ a, ENNReal.ofReal |f (F.position a y) a - f x a|) ≤ A) :
    let g := magnitude tile δ d
    let y := F.label (x, t)
    let H := phaseSection tile d
    ENNReal.ofReal ‖H t x - H u (F.position u y) * gridPhase (primitive g x t u)‖ ≤
      ENNReal.ofReal (min 2 (2 * D y / μ)) + ENNReal.ofReal (2 * Real.pi) *
      (ENNReal.ofReal (4 * μ) * A +
        ENNReal.ofReal (μ ^ 2) * (∫⁻ a, ENNReal.ofReal (g (x, a) ^ 2))) := by
  intro g y H
  have eq : F.position t y = x := F.position_label (x, t)
  have sm : μ ≤ 1 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_le_four]
  by_cases low : D y ≤ μ
  · have bound := budget.low y (low.trans cut)
    have atT := (bound t ht).2.2.2
    have atU := (bound u hu).2.2.2
    unfold pathResidual at atT atU
    rw [eq] at atT
    have approx := source_primitive hd hp hs pm cut F budget ht hu low (by rwa [eq])
    dsimp only at approx
    rw [eq] at approx
    have h := two_ends (k := primitive g x t u) (norm_phaseSection ..) atT atU
    apply (ENNReal.ofReal_le_ofReal h).trans
    apply (ENNReal.ofReal_add_le ..).trans
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    apply add_le_add
    · exact ENNReal.ofReal_le_ofReal (le_min (by linarith)
        (le_div_self (mul_nonneg (by norm_num) (budget.nonneg y)) pm sm))
    exact mul_le_mul_right (approx.trans (add_le_add (mul_le_mul_right drift _) le_rfl)) _
  rw [min_eq_left (show 2 ≤ 2 * D y / μ by rw [le_div_iff₀ pm]; linarith)]
  exact le_add_right (circle_cost (norm_phaseSection ..) (norm_phaseSection ..) _)

end SquarePacking.Deficiency.LocalEstimates
