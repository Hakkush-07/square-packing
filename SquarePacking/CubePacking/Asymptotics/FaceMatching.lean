module

public import SquarePacking.CubePacking.Asymptotics.NormalTensor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Pi

/-! # Face matching on a rectangular patch and the common-axis test at a junction -/

public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.HypercubePacking

private theorem integral_affine_symmetric (b u r : ℝ) :
    (∫ x in -r..r, b + u * x) = 2 * r * b := by
  have hi : IntervalIntegrable (fun x : ℝ => u * x) volume (-r) r :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => b) intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- On a fixed square patch, the volume between two ordered affine face graphs
controls both their offset at the center and the difference of their slopes. -/
theorem affine_face_gap {r b u v w : ℝ} (hr : 0 < r)
    (hgap : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, 0 ≤ b + u * x + v * y)
    (hw : (∫ x in -r..r, ∫ y in -r..r, b + u * x + v * y) ≤ w) :
    4 * r ^ 2 * b ≤ w ∧ 4 * r ^ 3 * (|u| + |v|) ≤ w := by
  simp_rw [integral_affine_symmetric] at hw
  rw [intervalIntegral.integral_const_mul, integral_affine_symmetric] at hw
  have hmin (a : ℝ) : ∃ x ∈ Icc (-r) r, a * x = -r * |a| := by
    by_cases h : 0 ≤ a
    · refine ⟨-r, ⟨le_rfl, by linarith⟩, ?_⟩
      rw [abs_of_nonneg h]; ring
    · refine ⟨r, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [abs_of_neg (lt_of_not_ge h)]; ring
  obtain ⟨x, hx, hux⟩ := hmin u
  obtain ⟨y, hy, hvy⟩ := hmin v
  have h := hgap x hx y hy
  rw [hux, hvy] at h
  constructor
  · linarith
  · nlinarith only [hw, mul_nonneg (sq_nonneg r) h]

namespace UnitCube

-- Two distinct columns of an orthogonal matrix cannot have exactly one common
-- nonzero position. On three rows this forces a singleton column unless some
-- column has full support. All 512 support patterns are checked here.
private theorem support_pattern : ∀ f : Fin 3 → Fin 3 → Bool,
    (∀ i, ∃ j, f i j = true) → (∀ j, ∃ i, f i j = true) → (∀ j, ∃ i, f i j = false) →
    (∀ j l, j ≠ l → ¬ ∃! i, f i j = true ∧ f i l = true) →
    ∃ j, ∃! i, f i j = true := by
  intro f hr hc hz hpair
  by_contra h
  unfold ExistsUnique at hpair h
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero,
    and_true, or_false] at hr hc hz hpair h
  norm_num at hpair h
  grind

/-- The algebraic part of the junction classification. If every column of a relative
orthogonal frame has a zero coordinate, the two frames share an unoriented axis. -/
theorem common_axis_of_zero_in_each_normal (q : UnitCube 3)
    (hz : ∀ j, ∃ i, q.heightRow i j = 0) : ∃ i j, |q.heightRow i j| = 1 := by
  classical
  let f (i j : Fin 3) := decide (q.heightRow i j ≠ 0)
  have hrow (i : Fin 3) : ∃ j, f i j = true := by
    simp only [f, decide_eq_true_eq]
    by_contra! h
    have hs := q.sum_sq_heightRow i
    simp [h] at hs
  have hcol (j : Fin 3) : ∃ i, f i j = true := by
    simp only [f, decide_eq_true_eq]
    by_contra! h
    have hs := q.sum_sq_heightColumn j
    simp [h] at hs
  have hzero (j : Fin 3) : ∃ i, f i j = false := by simpa [f] using hz j
  have htwo (j l : Fin 3) (hjl : j ≠ l) : ¬ ∃! i, f i j = true ∧ f i l = true := by
    rintro ⟨i, hi, huniq⟩
    have hprod : q.heightRow i j * q.heightRow i l ≠ 0 := by
      simp only [f, decide_eq_true_eq] at hi
      exact mul_ne_zero hi.1 hi.2
    apply hprod
    have hortho := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j l) q.normalMatrix_orthogonal
    simp only [Matrix.mul_apply, Matrix.transpose_apply, normalMatrix_apply, Matrix.one_apply,
      hjl, ↓reduceIte] at hortho
    rw [Finset.sum_eq_single i] at hortho
    · simpa [Matrix.one_apply, hjl] using hortho
    · intro a _ hai
      by_contra! h
      have hu : f a j = true ∧ f a l = true := by simpa [f] using mul_ne_zero_iff.mp h
      exact hai (huniq a hu)
    · simp
  obtain ⟨j, i, hi, hu⟩ := support_pattern f hrow hcol hzero htwo
  refine ⟨i, j, ?_⟩
  have hs := q.sum_sq_heightColumn j
  rw [Finset.sum_eq_single i] at hs
  · nlinarith only [sq_abs (q.heightRow i j), hs, abs_nonneg (q.heightRow i j)]
  · intro a _ hai
    have h : q.heightRow a j = 0 := by
      by_contra h
      exact hai (hu a (by simpa [f] using h))
    simp [h]
  · simp

end UnitCube
end SquarePacking.HypercubePacking
