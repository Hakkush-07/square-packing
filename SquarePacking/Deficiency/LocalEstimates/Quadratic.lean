module

public import SquarePacking.Deficiency.LocalEstimates.Drift
import SquarePacking.WastedSpace.GridThreshold.AxialTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic primitive on a straight column

Integrate from the observed section toward either exterior end. The
oriented integral therefore has opposite signs for the two walls.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

/-- The primitive from t toward u, in physical section coordinates. -/
def primitive (g : Point → ℝ) (x t u : ℝ) := ∫ r in t..u, g (x, r) ^ 2 / 2

private theorem secant_error {x y μ : ℝ} (hx : |x| ≤ μ) (hy : |y| ≤ μ)
    (small : μ ≤ slopeCutoffAngle) :
    |(Real.cos x)⁻¹ - 1 - y ^ 2 / 2| ≤ 4 * μ * |x - y| + μ ^ 2 * y ^ 2 := by
  have le : μ ≤ 1 := by unfold slopeCutoffAngle at small; linarith [Real.pi_le_four]
  have lo := WastedSpace.GridTile.sq_div_two_le_secant_sub_one (hy.trans le)
  rw [one_div] at lo
  have k : y ^ 2 ≤ μ ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have cos : 1 / 2 ≤ Real.cos y := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := y),
      pow_le_pow_left₀ ((abs_nonneg _).trans hy) le 2]
  have high : (Real.cos y)⁻¹ - 1 - y ^ 2 / 2 ≤ μ ^ 2 * y ^ 2 := by
    have cp : 0 < Real.cos y := by linarith
    have b := Real.one_sub_sq_div_two_le_cos (x := y)
    rw [sub_le_iff_le_add, sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ cp]
    linarith only [b, mul_le_mul_of_nonneg_left b (sq_nonneg y),
      mul_le_mul_of_nonneg_left cos (show 0 ≤ μ ^ 2 * y ^ 2 by positivity),
      mul_le_mul_of_nonneg_right k (sq_nonneg y), sq_nonneg (y ^ 2)]
  have diff := abs_le.mp (secant_difference hx hy small)
  exact abs_le.mpr ⟨by linarith [diff.1, show 0 ≤ μ ^ 2 * y ^ 2 by positivity],
    by linarith [diff.2]⟩

variable {ι : Type} {tile : ι → UnitSquare} {δ μ s r : ℝ} {d : TransportDirection}

/-- A single straightening error suffices for both endpoints. -/
theorem source_primitive
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (pm : 0 < μ) (cut : μ ≤ δ / 2)
    {v : Point → ℝ} (F : TransverseFlow v s) {D : ℝ → ℝ}
    (budget : EntryBudget tile δ d F r D) {t u y : ℝ} (ht : t ∈ Icc s r)
    (hu : u ∈ Icc s r) (low : D y ≤ μ)
    (line : ∀ a, let p := d.physical (F.position t y, a)
      ‖capField tile δ p‖ = |signedField tile δ p| ∧ ‖capField tile δ p‖ ≤ μ) :
    let g := magnitude tile δ d
    let f := traceLine tile δ d
    let x := F.position t y
    let Q := fun z => sourceIntegral F z (windowSource tile δ d) y
    ENNReal.ofReal |Q u - Q t - primitive g x t u| ≤
      ENNReal.ofReal (4 * μ) * (∫⁻ a, ENNReal.ofReal |f (F.position a y) a - f x a|) +
      ENNReal.ofReal (μ ^ 2) * (∫⁻ a, ENNReal.ofReal (g (x, a) ^ 2)) := by
  intro g f x Q
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let q := fun a => windowSource tile δ d (F.position a y, a)
  have cq : Continuous q := (window_source_regular hd hp hs d).1.continuous.comp
    ((F.continuous_trajectory y).prodMk continuous_id')
  have cg : Continuous (fun a : ℝ => g (x, a) ^ 2 / 2) :=
    (((field_regular hd hp cap).1.norm.comp
      (d.physical.continuous.comp (continuous_const.prodMk continuous_id'))).pow 2).div_const _
  have eq : Q u - Q t = ∫ a in t..u, q a := by
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (cq.intervalIntegrable s t) (cq.intervalIntegrable t u)).symm
  rw [eq, primitive, ← intervalIntegral.integral_sub (cq.intervalIntegrable t u)
    (cg.intervalIntegrable t u), ← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  have cf : Continuous (signedField tile δ) := (contDiff_signedField tile hd hp).continuous
  have m : Measurable (fun a => ENNReal.ofReal (4 * μ) *
      ENNReal.ofReal |f (F.position a y) a - f x a|) := by
    have c := cf.comp d.physical.continuous
    exact measurable_const.mul (((c.comp ((F.continuous_trajectory y).prodMk continuous_id')).sub
      (c.comp (continuous_const.prodMk continuous_id'))).abs.measurable.ennreal_ofReal)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left m]
  apply le_trans _ (setLIntegral_le_lintegral (uIoc t u) _)
  apply setLIntegral_mono' measurableSet_uIoc
  intro a ha
  have time := ordConnected_Icc.uIcc_subset ht hu (uIoc_subset_uIcc ha)
  have path : |f (F.position a y) a| ≤ μ := (Complex.abs_re_le_norm
    (capField tile δ (d.physical (F.sectionPath y a)))).trans
      (((budget.low y (low.trans cut) a time).1).trans low)
  have norm : g (x, a) = |f x a| := (line a).1
  have size : g (x, a) ≤ μ := (line a).2
  rw [Real.eNorm_eq_ofReal_abs, norm, sq_abs,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (secant_error path (norm.symm.trans_le size) (by linarith))

end SquarePacking.Deficiency.LocalEstimates
