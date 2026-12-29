module

public import SquarePacking.Deficiency.StripCover.Pointwise
import SquarePacking.Deficiency.StripCover.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer from column sums to weighted integrals on physical rows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open WastedSpace.SharpWaste

variable {n k a h : ℕ} {P : Packing (Fin n) k k} {c : ℕ → Ordered.Arc}
  {col : Fin n → ℕ} {τ e r : ℕ → ℝ} {m y η δ ν : ℝ}

/-- Loss from the two margins, tilt and phase errors, and the row budget. -/
def transferLoss (c : ℕ → Ordered.Arc) (k : ℕ) (τ e r : ℕ → ℝ) (m η B K : ℝ) :=
  (∑ j ∈ Finset.Ico 0 k, (2 * m * (|(c (j + 1)).tilt| * B) + cellError c τ e r B K j)) +
    B * η

theorem lowTilt_continuous (P : Packing (Fin n) k k)
    (pd : 0 < δ) (sd : δ ≤ Real.pi / 8) (ν y : ℝ) : Continuous (lowTilt P δ ν y) := by
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ((field_regular hd pd sd).1.norm.comp (continuous_id'.prodMk continuous_const)).min
    continuous_const

theorem test_integrable (P : Packing (Fin n) k k)
    (pd : 0 < δ) (sd : δ ≤ Real.pi / 8) {f : ℝ → ℝ} {B K : ℝ}
    (test : Ordered.Test f B K) (ν y l u : ℝ) :
    IntegrableOn (fun x => lowTilt P δ ν y x * f (rowLift P y x)) (Icc l u) := by
  have hi : IntegrableOn (lowTilt P δ ν y) (Icc l u) :=
    (lowTilt_continuous P pd sd ν y).integrableOn_Icc
  apply hi.mul_bdd (test.continuous.measurable.comp (rowLift_measurable P y)).aestronglyMeasurable
    (c := B)
  exact ae_of_all _ fun x => by
    rw [Function.comp_apply, Real.norm_of_nonneg (test.nonneg _)]
    exact test.bounded _

/-- The same loss applies to both halves and every intermediate cut. -/
theorem Alignment.transfer (A : Alignment P c a h col τ e r m)
    {D : ℝ → ℝ} (row : RowBound P y η D) (hy : y ∈ rows a h) (inside : a + h ≤ k)
    (nm : 0 ≤ m) (sm : m ≤ 1 / 2) (pd : 0 < δ) (sd : δ ≤ Real.pi / 8)
    (nv : 0 ≤ ν) (vd : ν ≤ δ) (cap : ∀ j < k, |(c (j + 1)).tilt| ≤ ν)
    (nr : ∀ j < k, 0 ≤ τ j + r j) {l u : ℕ} (lu : l ≤ u) (uk : u ≤ k)
    {f : ℝ → ℝ} {B K : ℝ} (test : Ordered.Test f B K) :
    Ordered.sample c (Finset.Ico l u) f ≤ transferLoss c k τ e r m η B K +
      ∫ x in (l : ℝ)..u, lowTilt P δ ν y x * f (rowLift P y x) := by
  let b := fun j => |(c (j + 1)).tilt| * f (c (j + 1)).start
  let F := fun x => lowTilt P δ ν y x * f (rowLift P y x)
  have ni := test.bound_nonneg
  have nk := test.slope_nonneg
  have nb (j) (_ : j < k) : 0 ≤ b j := mul_nonneg (abs_nonneg _) (test.nonneg _)
  have ne (j) (hj : j < k) : 0 ≤ cellError c τ e r B K j :=
    add_nonneg (mul_nonneg ni (A.nonneg j hj)) (mul_nonneg (by positivity) (nr j hj))
  have nn (x) : 0 ≤ F x + B * D x :=
    add_nonneg (mul_nonneg (le_min (norm_nonneg _) nv) (test.nonneg _))
      (mul_nonneg ni (row.nonneg _))
  have fi (s t) : IntegrableOn F (Icc s t) := test_integrable P pd sd test ν y s t
  have it (s t) : IntegrableOn (fun x => F x + B * D x) (Icc s t) :=
    (fi s t).add (row.integrable.const_mul B).integrableOn
  have paid := cells_integral lu uk nm sm nb ne nn it (fun j hj _ hx =>
    A.pointwise row hy inside nm pd sd nv vd hj (cap j hj) (nr j hj) test hx)
  have le : (l : ℝ) ≤ u := by exact_mod_cast lu
  rw [intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc,
    integral_add (fi _ _) (row.integrable.const_mul B).integrableOn,
    integral_const_mul] at paid
  have cost := mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral (s := Icc (l : ℝ) u) row.integrable
      (ae_of_all _ row.nonneg)).trans row.cost) ni
  rw [transferLoss, intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc,
    add_assoc, add_comm (B * η)]
  refine paid.trans (add_le_add (Finset.sum_le_sum fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (test.bounded _) (abs_nonneg _)) (by positivity)) le_rfl)
      (add_le_add le_rfl cost))

end SquarePacking.Deficiency.StripCover
