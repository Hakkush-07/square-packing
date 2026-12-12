module

public import SquarePacking.Piercing.Planar.Triangle.Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tangents of the overlap as a function of squared length

We write x = z² and differentiate in z. This avoids any need to
differentiate a square root at zero.
-/

@[expose] public section
noncomputable section

open Real Set
namespace SquarePacking.Piercing.Planar

theorem G_convex : ConvexOn ℝ (Icc 0 1) G := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy a b ha hb hab
  have hx₀ := hx.1
  have hy₀ := hy.1
  refine le_trans (g_antitone ?_)
    (g_convex.2 (mem_univ (√(1 + x))) (mem_univ (√(1 + y))) ha hb hab)
  have h := (convexOn_pow (𝕜 := ℝ) 2).2 (mem_Ici.mpr (sqrt_nonneg (1 + x)))
    (mem_Ici.mpr (sqrt_nonneg (1 + y))) ha hb hab
  simp only [smul_eq_mul, sq_sqrt (by positivity : 0 ≤ 1 + x),
    sq_sqrt (by positivity : 0 ≤ 1 + y)] at h ⊢
  apply (le_sqrt (by positivity) (by positivity)).mpr
  linarith only [h, hab]

theorem G_zero : G 0 = g 1 := by simp [G]

theorem G_one : G 1 = 0 := by
  rw [G, one_add_one_eq_two]
  exact g_eq_zero_of_sqrt_two_le le_rfl

theorem G_formula {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    π * G x = π - 3 - x + 4 * (√x - arctan (√x)) := by
  have h := g_long (one_le_sqrt.mpr (by linarith : 1 ≤ 1 + x))
    (sqrt_le_sqrt (by linarith : 1 + x ≤ 2))
  rw [sq_sqrt (by positivity : 0 ≤ 1 + x), add_sub_cancel_left, g_one] at h
  unfold G
  field_simp at h
  linarith only [h]

private theorem tangent_aux {u z : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    4 * (u - arctan u) + ((1 - u) ^ 2 / (1 + u ^ 2) - 1) * u ^ 2 ≤
    4 * (z - arctan z) + ((1 - u) ^ 2 / (1 + u ^ 2) - 1) * z ^ 2 := by
  let k := (1 - u) ^ 2 / (1 + u ^ 2)
  let f (t : ℝ) := 4 * (t - arctan t) + (k - 1) * t ^ 2
  have hd (t : ℝ) : HasDerivAt f
      (4 * t * (t - u) * (1 - t * u) / ((1 + t ^ 2) * (1 + u ^ 2))) t := by
    have hi := hasDerivAt_id' t
    convert ((hi.sub (hasDerivAt_arctan t)).const_mul 4).add
      ((hi.pow 2).const_mul (k - 1)) using 1
    norm_num [k]
    field_simp
    ring
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have h₁ (t : ℝ) (ht : t ≤ 1) : 0 ≤ 1 - t * u :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hu ht).trans hu')
  rcases le_total u z with h | h
  · have hm : MonotoneOn f (Icc u 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hf.continuous.continuousOn
        hf.differentiableOn
      intro t ht
      obtain ⟨lo, hi⟩ := interior_subset ht
      rw [(hd t).deriv]
      have ht₀ := hu.trans lo
      have hd₀ := sub_nonneg.mpr lo
      have hp := h₁ t hi
      positivity
    exact hm ⟨le_rfl, hu'⟩ ⟨h, hz'⟩ h
  · have hm : AntitoneOn f (Icc 0 u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hf.continuous.continuousOn
        hf.differentiableOn
      intro t ht
      obtain ⟨lo, hi⟩ := interior_subset ht
      rw [(hd t).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hi))
          (h₁ t (hi.trans hu'))) (by positivity)
    exact hm ⟨hz, h⟩ ⟨hu, le_rfl⟩ h

/-- Tangent at x = u² in the scale π G. -/
theorem G_tangent {x u : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    π - 3 - u ^ 2 + 4 * (u - arctan u) - (1 - u) ^ 2 / (1 + u ^ 2) * (x - u ^ 2) ≤
      π * G x := by
  have h := tangent_aux hu hu' (sqrt_nonneg x) (sqrt_le_one.mpr hx')
  rw [sq_sqrt hx] at h
  rw [G_formula hx hx']
  linarith only [h]

end SquarePacking.Piercing.Planar
