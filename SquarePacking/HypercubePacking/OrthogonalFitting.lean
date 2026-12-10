module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # Fitting two intrinsic directions to a planar square

We first choose the diagonals of the square. A rotation balances the difference
of the two squared diagonal components of each projected vector in proportion to
its missing squared length. Bessel's inequality then bounds every component.
-/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SquarePacking.HypercubePacking

private theorem equalize (f : ℝ → ℝ) (hf : Continuous f) (he : f (Real.pi / 2) = -f 0) :
    ∃ θ, f θ = 0 := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  rcases le_total (f 0) 0 with h | h
  · obtain ⟨θ, _, hz⟩ := intermediate_value_Icc hpi hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f 0) (f (Real.pi / 2)) from ⟨h, by linarith⟩)
    exact ⟨θ, hz⟩
  · obtain ⟨θ, _, hz⟩ := intermediate_value_Icc' hpi hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (Real.pi / 2)) (f 0) from ⟨by linarith, h⟩)
    exact ⟨θ, hz⟩

private theorem component_bounds {A B u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hpos : 0 < A + B)
    (he : B * u = A * v) (hs : |u + v| ≤ A + B) : |u| ≤ A ∧ |v| ≤ B := by
  have hu : (A + B) * u = A * (u + v) := by linarith only [he]
  have hv : (A + B) * v = B * (u + v) := by linarith only [he]
  have solve (w t : ℝ) (hw : 0 ≤ w) (heq : (A + B) * t = w * (u + v)) : |t| ≤ w := by
    have h := congrArg abs heq
    rw [abs_mul, abs_of_pos hpos, abs_mul, abs_of_nonneg hw] at h
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      (A + B) * |t| = w * |u + v| := h
      _ ≤ w * (A + B) := mul_le_mul_of_nonneg_left hs hw
      _ = (A + B) * w := mul_comm ..
  exact ⟨solve A u hA hu, solve B v hB hv⟩

private theorem widths_of_diagonals {u v : ℝ} (hu : 2 * u ^ 2 ≤ 1) (hv : 2 * v ^ 2 ≤ 1) :
    |(u + v) / Real.sqrt 2| + |(u - v) / Real.sqrt 2| ≤ 1 := by
  have hr := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hr₀ : 0 < Real.sqrt 2 := by positivity
  have h₁ : |2 * u| ≤ Real.sqrt 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr₀.le, sq_abs]; nlinarith
  have h₂ : |2 * v| ≤ Real.sqrt 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr₀.le, sq_abs]; nlinarith
  rw [abs_div, abs_div, abs_of_pos hr₀, ← add_div, div_le_one hr₀]
  rcases abs_le.mp h₁ with ⟨hl, hh⟩
  rcases abs_le.mp h₂ with ⟨hl', hh'⟩
  rcases le_total 0 (u + v) with h | h <;> rcases le_total 0 (u - v) with g | g <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h, g] <;> linarith

/-- For the two rows of a planar contraction there is a rotation of the coordinate
square in which each row has sum of absolute components at most one. -/
theorem orthogonal_fitting_coordinates (a b c e : ℝ)
    (H : ∀ p q : ℝ, (a*p+b*q)^2 + (c*p+e*q)^2 ≤ p^2+q^2) :
    ∃ p q : ℝ, p^2+q^2 = 1 ∧ |a*p+b*q| + |b*p-a*q| ≤ 1 ∧
      |c*p+e*q| + |e*p-c*q| ≤ 1 := by
  let A := 1 - (a^2+b^2)
  let B := 1 - (c^2+e^2)
  have hA : 0 ≤ A := by
    dsimp [A]
    nlinarith [H a b, sq_nonneg (c*a+e*b), sq_nonneg (a^2+b^2-1)]
  have hB : 0 ≤ B := by
    dsimp [B]
    nlinarith [H c e, sq_nonneg (a*c+b*e), sq_nonneg (c^2+e^2-1)]
  let U (t : ℝ) := a * Real.cos t + b * Real.sin t
  let V (t : ℝ) := b * Real.cos t - a * Real.sin t
  let X (t : ℝ) := c * Real.cos t + e * Real.sin t
  let Y (t : ℝ) := e * Real.cos t - c * Real.sin t
  let D (t : ℝ) := (U t)^2 - (V t)^2
  let E (t : ℝ) := (X t)^2 - (Y t)^2
  have rotate (w z : ℝ) : ∃ θ, w * D θ - z * E θ = 0 := by
    apply equalize (fun θ => w * D θ - z * E θ)
    · dsimp [D,E,U,V,X,Y]; fun_prop
    · simp [D,E,U,V,X,Y]; ring
  have balanced : ∃ θ, |D θ| ≤ A ∧ |E θ| ≤ B := by
    have sums (θ : ℝ) : |D θ + E θ| ≤ A + B := by
      have ha := H (Real.cos θ) (Real.sin θ)
      have hb := H (-Real.sin θ) (Real.cos θ)
      have hc := Real.sin_sq_add_cos_sq θ
      rw [abs_le]
      dsimp [D,E,U,V,X,Y,A,B]
      constructor <;> nlinarith only [ha, hb, hc,
        congrArg (· * (a^2+b^2+c^2+e^2)) hc]
    rcases eq_or_lt_of_le (add_nonneg hA hB) with hz | hp
    · obtain ⟨θ, hθ⟩ := rotate 1 0
      have hs := (abs_le.mp (sums θ))
      have hD : D θ = 0 := by linarith
      have hE : E θ = 0 := by linarith
      exact ⟨θ, by simpa [hD] using hA, by simpa [hE] using hB⟩
    · obtain ⟨θ, hθ⟩ := rotate B A
      exact ⟨θ, component_bounds hA hB hp (sub_eq_zero.mp hθ) (sums θ)⟩
  obtain ⟨θ, hD, hE⟩ := balanced
  have hc := Real.sin_sq_add_cos_sq θ
  have bounds (a b u v : ℝ) (he : u^2 + v^2 = a^2 + b^2)
      (hb : |u^2-v^2| ≤ 1-(a^2+b^2)) : 2*u^2 ≤ 1 ∧ 2*v^2 ≤ 1 := by
    obtain ⟨hl, hh⟩ := abs_le.mp hb
    constructor <;> linarith
  have hu := bounds a b (U θ) (V θ) (by
    dsimp [U,V]; linear_combination (a^2+b^2) * hc) hD
  have hv := bounds c e (X θ) (Y θ) (by
    dsimp [X,Y]; linear_combination (c^2+e^2) * hc) hE
  let r := Real.sqrt 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : r^2 = 2 := Real.sq_sqrt (by norm_num)
  let p := (Real.cos θ - Real.sin θ) / r
  let q := (Real.sin θ + Real.cos θ) / r
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp [p,q]; field_simp; nlinarith only [hs,hc]
  · have h := widths_of_diagonals hu.1 hu.2
    rw [show a*p+b*q = (U θ + V θ) / r by dsimp [p,q,U,V]; ring,
      show b*p-a*q = -((U θ - V θ) / r) by dsimp [p,q,U,V]; ring, abs_neg]
    exact h
  · have h := widths_of_diagonals hv.1 hv.2
    rw [show c*p+e*q = (X θ + Y θ) / r by dsimp [p,q,X,Y]; ring,
      show e*p-c*q = -((X θ - Y θ) / r) by dsimp [p,q,X,Y]; ring, abs_neg]
    exact h

/-- Given two orthonormal intrinsic axes and an orthonormal basis of the cutting
plane, rotate the basis so a unit square has width at most one along both axes. -/
theorem orthogonal_fitting {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : Fin 2 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ ∀ i,
      |⟪u i, p • v 0 + q • v 1⟫| + |⟪u i, p • v 1 - q • v 0⟫| ≤ 1 := by
  let a := ⟪u 0, v 0⟫
  let b := ⟪u 0, v 1⟫
  let c := ⟪u 1, v 0⟫
  let e := ⟪u 1, v 1⟫
  have H (p q : ℝ) : (a*p+b*q)^2 + (c*p+e*q)^2 ≤ p^2+q^2 := by
    have h := hu.sum_inner_products_le (s := Finset.univ) (p • v 0 + q • v 1)
    have hnorm : ‖p • v 0 + q • v 1‖ ^ 2 = p^2 + q^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp hv]
      norm_num [pow_two]
    simpa only [hnorm, Fin.sum_univ_two, real_inner_smul_right, inner_add_right, Real.norm_eq_abs,
      sq_abs, a, b, c, e, mul_comm] using h
  obtain ⟨p,q,hp,h₀,h₁⟩ := orthogonal_fitting_coordinates a b c e H
  refine ⟨p,q,hp, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right] <;>
    first | simpa only [a,b,mul_comm] using h₀ | simpa only [c,e,mul_comm] using h₁

end SquarePacking.HypercubePacking
