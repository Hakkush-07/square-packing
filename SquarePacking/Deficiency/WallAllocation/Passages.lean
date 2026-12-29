module

public import SquarePacking.Deficiency.WallAllocation.Low
public import SquarePacking.Deficiency.Sampling
public import SquarePacking.Deficiency.OrderedCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the ordered low-tilt tests to the two phase tests

Use the same height and low price on both sides of the split.
Only the integrated excess over that price needs to be small. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging Sampling Ordered

variable {g θ : ℝ → ℝ} {a b p ν H ε τ : ℝ}

private theorem test_bound (mθ : Measurable θ) (ab : a ≤ b) (nn : ∀ x, 0 ≤ g x)
    (np : 0 ≤ p) (nv : 0 ≤ ν) (nh : 0 ≤ H)
    (loss : (∫⁻ x in Ioc a b, ENNReal.ofReal (min (g x) ν - p)) ≤ ENNReal.ofReal H)
    {f : ℝ → ℝ} (test : Test f 1 (2 / ε)) :
    (∫ x in a..b, min (g x) ν * f (θ x)) ≤ H + p * ∫ x in Ioc a b, f (θ x) := by
  rw [intervalIntegral.integral_of_le ab]
  have mf : Measurable fun x => f (θ x) := test.continuous.measurable.comp mθ
  have integrable : Integrable (fun x => f (θ x)) (volume.restrict (Ioc a b)) := by
    apply (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (test.nonneg _)]
      exact test.bounded _
  have pos : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x => f (θ x) :=
    ae_of_all _ fun x => test.nonneg _
  have hi := integral_nonneg_of_ae pos
  by_cases int : Integrable (fun x => min (g x) ν * f (θ x)) (volume.restrict (Ioc a b))
  · apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg nh (mul_nonneg np hi))).mp
    rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun x =>
      mul_nonneg (le_min (nn x) nv) (test.nonneg _)),
      ENNReal.ofReal_add nh (mul_nonneg np hi), ENNReal.ofReal_mul np,
      ofReal_integral_eq_lintegral_ofReal integrable pos]
    apply le_trans _ (add_le_add loss le_rfl)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ (mf.ennreal_ofReal.const_mul _)]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ENNReal.ofReal_mul np]
    have le : min (g x) ν * f (θ x) ≤ max (min (g x) ν - p) 0 + p * f (θ x) := by
      have step := mul_le_mul (le_max_left (min (g x) ν - p) 0) (test.bounded (θ x))
        (test.nonneg _) (le_max_right ..)
      linarith only [step]
    apply (ENNReal.ofReal_le_ofReal le).trans
    rw [ENNReal.ofReal_add (le_max_right ..) (mul_nonneg np (test.nonneg _)),
      ← ENNReal.ofReal_toReal (ENNReal.ofReal_ne_top (r := min (g x) ν - p)),
      ENNReal.toReal_ofReal']
  rw [integral_undef int]
  exact add_nonneg nh (mul_nonneg np hi)

theorem two_passages {k j : ℕ} (jk : j ≤ k) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ g x)
    (np : 0 ≤ p) (nv : 0 ≤ ν) (nh : 0 ≤ H)
    (loss : (∫⁻ x in Icc (0 : ℝ) k, ENNReal.ofReal (min (g x) ν - p)) ≤ ENNReal.ofReal H)
    (pass : ∀ f : ℝ → ℝ, Test f 1 (2 / ε) →
      (∫ z in (0 : ℝ)..1, f z) - τ ≤
        min (∫ x in (0 : ℝ)..j, min (g x) ν * f (θ x))
          (∫ x in (j : ℝ)..k, min (g x) ν * f (θ x))) :
    let μ := volume.restrict (Ioc (0 : ℝ) k)
    Coverage (μ.restrict (Iic (j : ℝ))) θ ε (τ + H) p ∧
    Coverage (μ.restrict (Iic (j : ℝ))ᶜ) θ ε (τ + H) p := by
  intro μ
  have le : (j : ℝ) ≤ k := by exact_mod_cast jk
  have nj : 0 ≤ (j : ℝ) := by positivity
  have left : μ.restrict (Iic (j : ℝ)) = volume.restrict (Ioc (0 : ℝ) j) := by
    rw [show μ = volume.restrict (Ioc (0 : ℝ) k) from rfl,
      Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans le⟩⟩
  have right : μ.restrict (Iic (j : ℝ))ᶜ = volume.restrict (Ioc (j : ℝ) k) := by
    unfold μ
    rw [compl_Iic, Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,nj.trans_lt h.1,h.2⟩⟩
  rw [left, right]
  constructor
  · intro f test
    have cmp := test_bound mθ nj nn np nv nh
      ((lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl le))).trans loss) test
    linarith only [cmp, (le_min_iff.mp (pass f test)).1]
  · intro f test
    have cmp := test_bound mθ le nn np nv nh
      ((lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc nj le_rfl))).trans loss) test
    linarith only [cmp, (le_min_iff.mp (pass f test)).2]

end SquarePacking.Deficiency.WallAllocation
