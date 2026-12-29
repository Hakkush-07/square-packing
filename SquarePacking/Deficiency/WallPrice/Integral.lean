module

public import SquarePacking.Deficiency.WallPrice.Limits
public import SquarePacking.Deficiency.WallPrice.Measurable
public import SquarePacking.Deficiency.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated jump estimate for a wall sample

A bound on projected masses supplies both integrability and the
numerical estimate in the mesh theorem. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter Sampling
open scoped Topology

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Type*} [LinearOrder X] {m : ℕ} {l r : ℕ → Option X}
    {u : α × ℝ → X → ℝ} {H : ℝ}

theorem wall_jumps (hu : ∀ x ∈ columns m l ++ columns m r, Measurable (fun z => u z x))
    (μ : ℕ → ℕ → Measure ℝ) [∀ j n, SFinite (μ j n)]
    (h : ℕ → ℝ) (pos : ∀ i, 0 < h i) (shrink : Tendsto h atTop (𝓝 0))
    (nh : 0 ≤ H)
    (total : liminf (fun j => liminf (fun n => μ j n univ) atTop) atTop ≤ ENNReal.ofReal H)
    (point : ∀ᵐ v : ℝ, ∀ᶠ j in atTop, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - h i) * (4 * Real.sqrt 8 * ∑ a : α, jumps m l r (u (a, v)))) *
        ENNReal.ofReal (h i) ≤ μ j n (Icc (v - h i / 2) (v + h i / 2)) +
          ENNReal.ofReal ε * ENNReal.ofReal (h i)) :
    let ν := (Measure.count : Measure α).prod (volume : Measure ℝ)
    Integrable (fun z => jumps m l r (u z)) ν ∧
      (∫ z, jumps m l r (u z) ∂ν) ≤ H / (4 * Real.sqrt 8) := by
  intro ν
  have pc : 0 < 4 * Real.sqrt 8 := by positivity
  have mj := measurable_jumps hu
  have nn (z) := jumps_nonneg m l r (u z)
  have bound : (∫⁻ z, ENNReal.ofReal (jumps m l r (u z)) ∂ν) ≤
      ENNReal.ofReal (H / (4 * Real.sqrt 8)) := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pc).ne'
      ENNReal.ofReal_ne_top).mp
    unfold ν
    rw [← ENNReal.ofReal_mul pc.le, mul_div_cancel₀ H pc.ne',
      lintegral_prod_symm _ mj.ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ ((wall_limit μ h pos shrink _ point).trans total)
    apply lintegral_mono
    intro v
    dsimp only
    rw [lintegral_count, tsum_fintype, ENNReal.ofReal_mul pc.le,
      ENNReal.ofReal_sum_of_nonneg (fun a _ => nn (a, v))]
  have ij : Integrable (fun z => jumps m l r (u z)) ν := by
    refine ⟨mj.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.eNorm_eq_ofReal (nn _)]
    exact lt_of_le_of_lt bound ENNReal.ofReal_lt_top
  refine ⟨ij, (ENNReal.ofReal_le_ofReal_iff (div_nonneg nh pc.le)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal ij (Eventually.of_forall nn)]
  exact bound

end SquarePacking.Deficiency.WallPrice
