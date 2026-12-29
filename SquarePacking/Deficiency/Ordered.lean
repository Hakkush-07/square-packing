module

public import SquarePacking.Deficiency.Ordered.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered covering by column arcs

The finite implication from (O4) to (O5). Given the signed column data,
a single cut in spatial order works for all nonnegative periodic Lipschitz
tests on both sides. Constructing these data from a packing is separate.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Ordered

variable {a : ℕ → Arc} {n : ℕ} {t M P R η : ℝ}

private theorem column_error (b : Arc) (ht : 0 ≤ t) (hb : |b.tilt| ≤ M) :
    |b.coeff t * b.travel - b.tilt ^ 2| ≤
      M * |b.travel - b.tilt| + t * |b.tilt| := by
  rw [show b.coeff t * b.travel - b.tilt ^ 2 =
    b.coeff t * (b.travel - b.tilt) + (b.coeff t - b.tilt) * b.tilt by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ((abs_clip_le ht _).trans hb) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (clip_shift ht _) (abs_nonneg _))

/-- The total cost of using actual travel and clipped tilts. -/
theorem gain_error (ht : 0 ≤ t) (hM : ∀ i < n, |(a (i + 1)).tilt| ≤ M) :
    |totalGain a t n - energy a n| ≤
      M * travelError a n + t * Real.sqrt (n * energy a n) := by
  have cs : (∑ i ∈ Finset.Ico 0 n, |(a (i + 1)).tilt|) ≤ Real.sqrt (n * energy a n) := by
    apply Real.le_sqrt_of_sq_le
    simpa [energy, Nat.Ico_zero_eq_range] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.Ico 0 n) (fun _ => (1 : ℝ)) (fun i => |(a (i + 1)).tilt|)
  rw [totalGain, energy, ← Finset.sum_sub_distrib]
  have bound := Finset.sum_le_sum (s := Finset.Ico 0 n)
    fun i hi => column_error (a (i + 1)) ht (hM i (Finset.mem_Ico.mp hi).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at bound
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cs ht)))

private theorem travel_bound (hM : ∀ i < n, |(a (i + 1)).tilt| ≤ M) (i : ℕ) (hi : i < n) :
    |(a (i + 1)).travel| ≤ M + travelError a n := by
  have e : |(a (i + 1)).travel - (a (i + 1)).tilt| ≤ travelError a n :=
    Finset.single_le_sum (f := fun j => |(a (j + 1)).travel - (a (j + 1)).tilt|)
      (fun _ _ => abs_nonneg _) (Finset.mem_Ico.mpr ⟨Nat.zero_le i, hi⟩)
  rw [add_comm M]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans e)).trans
    (add_le_add le_rfl (hM i hi))

/-- Finite ordered covering (O5). Here M bounds the original tilts, P is
a positive lower bound witnessed by one clipped tilt, and R bounds the
excess price. The split precedes the choice of the test and its bounds. -/
theorem ordered_cover (h₀ : (a 0).tilt = 0) (h₁ : (a (n + 1)).tilt = 0)
    (ht : 0 ≤ t) (hM : ∀ i < n, |(a (i + 1)).tilt| ≤ M)
    (hP : 0 < P) (peak : ∃ i < n, P ≤ |(a (i + 1)).coeff t|)
    (cost : totalPrice a t n ≤ energy a n + R) (hη : 0 ≤ η)
    (budget : R + M * travelError a n + t * Real.sqrt (n * energy a n) ≤ η * P) :
    ∃ j ≤ n, ∀ (h : ℝ → ℝ) (B K : ℝ), Test h B K →
      (∫ z in (0 : ℝ)..1, h z) - (B * (2 * η + M + 2 * travelError a n) +
        K * energy a n / 2) ≤
          min (sample a (Finset.Ico 0 j) h) (sample a (Finset.Ico j n) h) := by
  obtain ⟨i, hi, hiP⟩ := peak
  have large : 2 * P ≤ totalPrice a t n :=
    (mul_le_mul_of_nonneg_left hiP zero_le_two).trans (peak_price t h₀ h₁ hi)
  have hp := lt_of_lt_of_le (mul_pos zero_lt_two hP) large
  have hd : 2 * (totalPrice a t n - totalGain a t n) ≤ η * totalPrice a t n := by
    linarith only [cost, budget, (abs_le.mp (gain_error ht hM)).1,
      mul_le_mul_of_nonneg_left large hη]
  have hH := (abs_nonneg _).trans (travel_bound hM i hi)
  obtain ⟨j, hj, hl, hr⟩ := common_split h₀ h₁ hp hη hd hH (travel_bound hM)
  refine ⟨j, hj, ?_⟩
  intro h B K test
  have left := test.cover (Finset.Ico_subset_Ico_right hj) (hl.trans (le_add_of_nonneg_right hH))
  have right := test.cover (Finset.Ico_subset_Ico_left (Nat.zero_le j)) hr
  exact le_min (by linarith only [left]) (by linarith only [right])

end SquarePacking.Deficiency.Ordered
