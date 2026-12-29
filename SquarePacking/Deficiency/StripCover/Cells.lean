module

public import SquarePacking.Deficiency.StripCover.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding estimates from the central part of each cell

The error for a subset of columns never exceeds the full budget. Thus
the two sides of any integer cut may use the same physical row.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

private theorem cell_integral {j : ℕ} {m b e : ℝ} {F : ℝ → ℝ}
    (nm : 0 ≤ m) (sm : m ≤ 1 / 2) (ne : 0 ≤ e)
    (nf : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (Icc (j : ℝ) (j + 1)))
    (on_core : ∀ x ∈ core j m, b ≤ e + F x) :
    b ≤ 2 * m * b + e + ∫ x in (j : ℝ)..j + 1, F x := by
  have sub : core j m ⊆ Icc (j : ℝ) (j + 1) := by
    rintro x ⟨l, u⟩
    exact ⟨by linarith, by linarith⟩
  have h := setIntegral_mono_on (f := fun _ => b - e) (integrableOn_const measure_Ioo_lt_top.ne)
    (hi.mono_set sub) measurableSet_Ioo (fun x hx => sub_le_iff_le_add'.mpr (on_core x hx))
  have i := h.trans (setIntegral_mono_set hi (ae_of_all _ nf) (Filter.Eventually.of_forall sub))
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (by linarith),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at i
  linarith only [i, mul_nonneg nm ne]

/-- Sum a pointwise estimate for every contiguous family of whole columns.
No continuity of the phase at the boundaries of the tiles is needed. -/
theorem cells_integral {k l u : ℕ} {m : ℝ} {b e : ℕ → ℝ} {F : ℝ → ℝ}
    (lu : l ≤ u) (uk : u ≤ k) (nm : 0 ≤ m) (sm : m ≤ 1 / 2)
    (nb : ∀ j < k, 0 ≤ b j) (ne : ∀ j < k, 0 ≤ e j)
    (nf : ∀ x, 0 ≤ F x) (hi : ∀ s t : ℝ, IntegrableOn F (Icc s t))
    (est : ∀ j < k, ∀ x ∈ core j m, b j ≤ e j + F x) :
    (∑ j ∈ Finset.Ico l u, b j) ≤
      (∑ j ∈ Finset.Ico 0 k, (2 * m * b j + e j)) + ∫ x in (l : ℝ)..u, F x := by
  have whole (j : ℕ) (_ : j ∈ Ico l u) :
      IntervalIntegrable F volume (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by push_cast; linarith)]
    exact hi _ _
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := Nat.cast) lu whole]
  have sub := Finset.Ico_subset_Ico (Nat.zero_le l) uk
  apply le_trans _ (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun j => 2 * m * b j + e j) (fun j hj _ =>
      add_nonneg (mul_nonneg (by positivity) (nb j (Finset.mem_Ico.mp hj).2))
        (ne j (Finset.mem_Ico.mp hj).2))) le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have jk := (Finset.mem_Ico.mp (sub hj)).2
  push_cast
  exact cell_integral nm sm (ne j jk) nf (hi _ _) (est j jk)

end SquarePacking.Deficiency.StripCover
