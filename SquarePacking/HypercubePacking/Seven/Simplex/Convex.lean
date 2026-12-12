module

public import SquarePacking.HypercubePacking.Seven.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar interpolation inequalities for the two simplex tests

The spectral terms admit explicit supporting lines. The two square-root
terms use weighted Cauchy–Schwarz and a quadratic majorant for uv/(u+v).
All four inequalities allow zero barycentric weights.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace SquarePacking.HypercubePacking.Seven

def alpha (z : ℝ) := (1 - √z * √(1 / 7)) / (1 - z)

def pairRoot (u v : ℝ) := √(u * v / (u + v))

variable {w : Vec}

private theorem tangent (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (f : ℝ → ℝ) (z : Vec) (slope : ℝ)
    (h : ∀ j, f (∑ i, w i * z i) + slope * (z j - ∑ i, w i * z i) ≤ f (z j)) :
    f (∑ i, w i * z i) ≤ ∑ j, w j * f (z j) := by
  let m := ∑ i, w i * z i
  calc
    _ = ∑ j, (w j * f m + slope * (w j * z j - w j * m)) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, hs]
      simp [m]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub, mul_left_comm slope, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h j) (hw j)

/-- The cubic moment in square-root coordinates lies above its tangent,
including at zero. -/
theorem moment_jensen (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (z : Vec) (hz : ∀ j, 0 ≤ z j) :
    (∑ j, w j * z j) * √(∑ j, w j * z j) ≤ ∑ j, w j * (z j * √(z j)) := by
  let m := ∑ j, w j * z j
  have hm : 0 ≤ m := sum_nonneg fun j _ => mul_nonneg (hw j) (hz j)
  refine tangent hw hs (fun t => t * √t) z (3 / 2 * √m) fun j => ?_
  change m * √m + 3 / 2 * √m * (z j - m) ≤ z j * √(z j)
  have eq : z j * √(z j) - (m * √m + 3 / 2 * √m * (z j - m)) =
      (√(z j) - √m) ^ 2 * (2 * √(z j) + √m) / 2 := by
    linear_combination (3 / 2 * √m - √(z j)) * sq_sqrt (hz j) - (√m / 2) * sq_sqrt hm
  rw [← sub_nonneg, eq]
  positivity

theorem one_le_alpha {z : ℝ} (hz : z ∈ Set.Icc (1 / 7 : ℝ) (5 / 6)) : 1 ≤ alpha z := by
  have hz' : 0 < 1 - z := by linarith only [hz.2]
  rw [alpha, le_div_iff₀ hz']
  linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt hz.1) (sqrt_nonneg z),
    sq_sqrt (show 0 ≤ z by linarith only [hz.1])]

private def slope (m : ℝ) := (alpha m - √(1 / 7) / (2 * √m)) / (1 - m)

private theorem alpha_tangent {m z : ℝ} (hm : m ∈ Set.Icc (1 / 7 : ℝ) (5 / 6))
    (hz : z ∈ Set.Icc (1 / 7 : ℝ) (5 / 6)) :
    alpha m + slope m * (z - m) ≤ alpha z := by
  have hm₀ : 0 < m := by linarith only [hm.1]
  have hm₁ : 0 < 1 - m := by linarith only [hm.2]
  have hz₁ : 0 < 1 - z := by linarith only [hz.2]
  let b := √(1 / 7) / (2 * √m)
  have hb : b * (2 * √m) = √(1 / 7) := div_mul_cancel₀ _ (by positivity)
  have hb₁ : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity : 0 < 2 * √m)]
    linarith only [sqrt_le_sqrt hm.1, sqrt_nonneg m]
  have hd : 0 ≤ slope m :=
    div_nonneg (sub_nonneg.mpr (hb₁.trans (one_le_alpha hm))) hm₁.le
  have hd' : slope m * (1 - m) = alpha m - b := div_mul_cancel₀ _ hm₁.ne'
  have am : alpha m * (1 - m) = 1 - √m * √(1 / 7) := div_mul_cancel₀ _ hm₁.ne'
  have az : alpha z * (1 - z) = 1 - √z * √(1 / 7) := div_mul_cancel₀ _ hz₁.ne'
  have eq : (alpha z - (alpha m + slope m * (z - m))) * (1 - z) =
      b * (√z - √m) ^ 2 + slope m * (z - m) ^ 2 := by
    linear_combination az - am - (z - m) * hd' + (√z - √m) * hb +
      b * sq_sqrt hm₀.le - b * sq_sqrt (show 0 ≤ z by linarith only [hz.1])
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hz₁
  rw [eq]
  unfold b
  positivity

theorem alpha_jensen (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (z : Vec) (hz : ∀ j, z j ∈ Set.Icc (1 / 7 : ℝ) (5 / 6)) :
    alpha (∑ j, w j * z j) ≤ ∑ j, w j * alpha (z j) := by
  have hm : (∑ j, w j * z j) ∈ Set.Icc (1 / 7 : ℝ) (5 / 6) := by
    constructor
    · have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hz j).1 (hw j)
      rwa [← sum_mul, hs, one_mul] at h
    · have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hz j).2 (hw j)
      rwa [← sum_mul, hs, one_mul] at h
  exact tangent hw hs alpha z _ fun j => alpha_tangent hm (hz j)

private theorem geometric (hw : ∀ j, 0 ≤ w j) (u v : Vec)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) :
    ∑ j, w j * (√(u j) * √(v j)) ≤ √(∑ j, w j * u j) * √(∑ j, w j * v j) := by
  have h := sum_mul_le_sqrt_mul_sqrt univ (fun j => √(w j) * √(u j))
    (fun j => √(w j) * √(v j))
  simp only [mul_pow, sq_sqrt (hw _), sq_sqrt (hu _), sq_sqrt (hv _)] at h
  refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) h
  linear_combination -(√(u j) * √(v j)) * sq_sqrt (hw j)

theorem arc_jensen (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (z : Vec) (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, w j * (√(z j) * √(1 - z j)) ≤
      √(∑ j, w j * z j) * √(1 - ∑ j, w j * z j) := by
  have h := geometric hw z (fun j => 1 - z j) (fun j => (hz j).1)
    (fun j => sub_nonneg.mpr (hz j).2)
  simpa only [mul_sub, mul_one, sum_sub_distrib, hs] using h

private theorem quadratic_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (r : ℝ) :
    u * v / (u + v) ≤ u * r ^ 2 + v * (1 - r) ^ 2 := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  rw [div_le_iff₀ h]
  linarith only [sq_nonneg (u * r - v * (1 - r))]

private theorem minimizer {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ r : ℝ, u * r ^ 2 + v * (1 - r) ^ 2 = u * v / (u + v) := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have hv' : v = 0 := by linarith
    exact ⟨0, by simp [hv']⟩
  refine ⟨v / (u + v), ?_⟩
  field_simp
  ring

/-- Concavity at the origin uses the same convention as the verifier.
If both arguments vanish then Lean's division returns zero. -/
theorem pairRoot_jensen (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (u v : Vec)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) :
    ∑ j, w j * pairRoot (u j) (v j) ≤ pairRoot (∑ j, w j * u j) (∑ j, w j * v j) := by
  have h := geometric hw (fun j => u j * v j / (u j + v j)) (fun _ => 1)
    (fun j => div_nonneg (mul_nonneg (hu j) (hv j)) (add_nonneg (hu j) (hv j)))
    (fun _ => zero_le_one)
  simp only [sqrt_one, mul_one, hs] at h
  apply h.trans
  apply sqrt_le_sqrt
  obtain ⟨r, hr⟩ := minimizer (sum_nonneg (s := univ) fun j _ => mul_nonneg (hw j) (hu j))
    (sum_nonneg (s := univ) fun j _ => mul_nonneg (hw j) (hv j))
  rw [← hr, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (quadratic_bound (hu j) (hv j) r) (hw j)

end SquarePacking.HypercubePacking.Seven
