module

public import SquarePacking.Piercing.Planar.Overlap.Shape

/-! # Truncation at a single orientation

Each endpoint overlap gains a term for every projection above one. The
triangle overlap can cost at most (1−q) times the excess of each span,
because its two spans are both at least (1+q)/2. Each span is itself a
projection, so the remaining terms can be averaged one edge at a time.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar.Truncate

open Finset

def excess (x : ℝ) := max (x - 1) 0

def credit (q u v : ℝ) := excess u * (q - v)

def correction (q u v : ℝ) := credit q u v + credit q v u

private theorem excess_nonneg (x : ℝ) : 0 ≤ excess x := le_max_right _ _

private theorem split_factor (x : ℝ) : max (1 - x) 0 = 1 - x + excess x := by
  unfold excess
  rcases le_total x 1 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

private theorem edge_gain (q u v : ℝ) :
    (1 - u) * (1 - v) + correction q u v + (1 - q) * (excess u + excess v) ≤
      overlap u v := by
  rw [overlap, split_factor, split_factor]
  unfold correction credit
  linarith only [mul_nonneg (excess_nonneg u) (excess_nonneg v)]

private theorem triple_loss {q W H : ℝ} (hq : q ≤ 1)
    (hw : 1 + q ≤ 2 * W) (hh : 1 + q ≤ 2 * H) :
    2 * overlap W H ≤ 2 * ((1 - W) * (1 - H)) + (1 - q) * (excess W + excess H) := by
  have h₁ : max (1 - H) 0 ≤ (1 - q) / 2 := max_le (by linarith) (by linarith)
  have h₂ : 1 - W ≤ (1 - q) / 2 := by linarith
  have ht := mul_le_mul_of_nonneg_left h₁ (excess_nonneg W)
  rw [split_factor] at ht
  rw [overlap, split_factor, split_factor]
  linarith only [ht, mul_le_mul_of_nonneg_left h₂ (excess_nonneg H)]

private theorem span_lower {c q W H A : ℝ} (hc : 0 < c) (hw : 0 ≤ W)
    (hh : H ≤ c) (ha : c * (1 + q) ≤ 4 * A) (hbox : 2 * A ≤ W * H) :
    1 + q ≤ 2 * W := by
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [ha, hbox, mul_le_mul_of_nonneg_left hh hw]

theorem pointwise {u v : Fin 3 → ℝ} {W H q c A : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (wu : ∃ i, W = u i) (wv : ∃ i, H = v i)
    (hc : 0 < c) (hw : W ≤ c) (hh : H ≤ c)
    (hq : q ≤ 1) (ha : c * (1 + q) ≤ 4 * A) (hbox : 2 * A ≤ W * H)
    (raw : (∑ i, (1 - u i) * (1 - v i)) - 2 * ((1 - W) * (1 - H)) = 1 - 2 * A) :
    1 - 2 * A + (∑ i, correction q (u i) (v i)) ≤
      (∑ i, overlap (u i) (v i)) - 2 * overlap W H := by
  obtain ⟨i, rfl⟩ := wu
  obtain ⟨j, rfl⟩ := wv
  have h₁ := span_lower hc (hu i) hh ha hbox
  have h₂ := span_lower hc (hv j) hw ha (by rwa [mul_comm (v j)])
  have h₃ := single_le_sum (f := fun k => excess (u k)) (fun _ _ => excess_nonneg _) (mem_univ i)
  have h₄ := single_le_sum (f := fun k => excess (v k)) (fun _ _ => excess_nonneg _) (mem_univ j)
  have h₅ := sum_le_sum (s := univ) (fun k _ => edge_gain q (u k) (v k))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib] at h₅
  linarith only [raw, h₅, triple_loss hq h₁ h₂,
    mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (sub_nonneg.mpr hq)]

end SquarePacking.Piercing.Planar.Truncate
