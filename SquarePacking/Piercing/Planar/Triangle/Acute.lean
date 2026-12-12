module

public import SquarePacking.Piercing.Planar.Overlap.Shape

/-! # Projected edge lengths and the acute overlap identity

The three absolute projections onto an axis sum to twice their maximum.
When the two maxima are on different edges, the doubled triangle area is
the area of the bounding box minus the product of the two cross projections.
Acute triangles always have this pattern, even if some projections vanish.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open Finset

/-- Squared edge lengths from the absolute coordinate differences. -/
def sideSq (u v : Fin 3 → ℝ) (i : Fin 3) := u i ^ 2 + v i ^ 2

variable {u v : Fin 3 → ℝ} {i j k : Fin 3} {A : ℝ}

private theorem others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  revert i
  decide

private theorem third (i j : Fin 3) : ∃ k : Fin 3, j ≠ k ∧ k ≠ i := by
  revert i j
  decide

private theorem sum_three (f : Fin 3 → ℝ) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∑ n, f n = f i + f j + f k := by
  have h : ({i, j, k} : Finset (Fin 3)) = univ := by
    revert i j k
    decide
  rw [← h, sum_insert (by simp [hij, hki.symm]), sum_insert (by simp [hjk]), sum_singleton,
    add_assoc]

private theorem split_span (h : ∑ n, u n = 2 * u i)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : u i = u j + u k := by
  rw [sum_three u hij hjk hki] at h
  linarith only [h]

private theorem reorder {s : Fin 3 → ℝ}
    (h : 16 * A ^ 2 = 4 * s 0 * s 1 - (s 0 + s 1 - s 2) ^ 2)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    16 * A ^ 2 = 4 * s i * s j - (s i + s j - s k) ^ 2 := by
  have hs := sum_three s hij hjk hki
  have ht := sum_three (fun n => s n ^ 2) hij hjk hki
  rw [Fin.sum_univ_three] at hs ht
  linarith only [h, ht, congrArg (fun a : ℝ => a ^ 2) hs]

private theorem cross_area (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (heron : 16 * A ^ 2 = 4 * sideSq u v 0 * sideSq u v 1 -
      (sideSq u v 0 + sideSq u v 1 - sideSq u v 2) ^ 2)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (wu : u i = u j + u k) (wv : v j = v i + v k) :
    |2 * A| = u i * v j - u j * v i := by
  have pos : 0 ≤ u i * v j - u j * v i := by
    rw [wu, wv]
    linarith only [mul_nonneg (hu k) (hv i), mul_nonneg (hu j) (hv k),
      mul_nonneg (hu k) (hv k)]
  apply (sq_eq_sq₀ (abs_nonneg _) pos).mp
  have h := reorder heron hij hjk hki
  unfold sideSq at h
  rw [wu, wv] at h
  rw [sq_abs, wu, wv]
  linarith only [h]

/-- Twice the area is at most the product of the two projected spans.
The longest horizontal and vertical projections may belong to the same edge. -/
theorem area_le_box (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (wu : ∃ i, ∑ j, u j = 2 * u i) (wv : ∃ i, ∑ j, v j = 2 * v i)
    (heron : 16 * A ^ 2 = 4 * sideSq u v 0 * sideSq u v 1 -
      (sideSq u v 0 + sideSq u v 1 - sideSq u v 2) ^ 2) :
    2 * A ≤ ((∑ i, u i) / 2) * ((∑ i, v i) / 2) := by
  obtain ⟨i, hi⟩ := wu
  obtain ⟨j, hj⟩ := wv
  rw [hi, hj, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  by_cases same : i = j
  · subst j
    obtain ⟨j, k, hij, hjk, hki⟩ := others i
    have hu' := split_span hi hij hjk hki
    have hv' := split_span hj hij hjk hki
    have h := reorder heron hij hjk hki
    unfold sideSq at h
    rw [hu', hv'] at h
    have he : (2 * A) ^ 2 = (u j * v k - u k * v j) ^ 2 := by linarith only [h]
    apply le_of_sq_le_sq _ (mul_nonneg (hu i) (hv i))
    rw [he, hu', hv']
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith only [mul_nonneg (hu j) (hv j), mul_nonneg (hu j) (hv k),
      mul_nonneg (hu k) (hv j), mul_nonneg (hu k) (hv k)]
  · obtain ⟨k, hjk, hki⟩ := third i j
    have h := cross_area hu hv heron same hjk hki (split_span hi same hjk hki)
      (split_span hj (Ne.symm same) hki.symm hjk.symm)
    linarith only [h, le_abs_self (2 * A), mul_nonneg (hu j) (hv i)]

/-- Without truncating the factors, the overlap identity holds for every
acute triangle, regardless of the longest side. -/
theorem acute_untruncated (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (wu : ∃ i, ∑ j, u j = 2 * u i) (wv : ∃ i, ∑ j, v j = 2 * v i)
    (heron : 16 * A ^ 2 = 4 * sideSq u v 0 * sideSq u v 1 -
      (sideSq u v 0 + sideSq u v 1 - sideSq u v 2) ^ 2)
    (hA : 0 < A)
    (acute : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      sideSq u v i < sideSq u v j + sideSq u v k) :
    (∑ i, (1 - u i) * (1 - v i)) -
      2 * ((1 - (∑ i, u i) / 2) * (1 - (∑ i, v i) / 2)) = 1 - 2 * A := by
  obtain ⟨i, hi⟩ := wu
  obtain ⟨j, hj⟩ := wv
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨j, k, ha, hb, hc⟩ := others i
    have h := acute i j k ha hb hc
    unfold sideSq at h
    rw [split_span hi ha hb hc, split_span hj ha hb hc] at h
    linarith only [h, mul_nonneg (hu j) (hu k), mul_nonneg (hv j) (hv k)]
  obtain ⟨k, hjk, hki⟩ := third i j
  have ui := split_span hi hij hjk hki
  have vj := split_span hj hij.symm hki.symm hjk.symm
  have h := cross_area hu hv heron hij hjk hki ui vj
  rw [abs_of_pos (by positivity : 0 < 2 * A), ui, vj] at h
  rw [sum_three _ hij hjk hki, hi, hj, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [ui, vj]
  linarith only [h]

/-- For acute triangles of longest side at most one, the overlap expression
is independent of the orientation of the coordinate axes. -/
theorem acute_overlap (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (wu : ∃ i, ∑ j, u j = 2 * u i) (wv : ∃ i, ∑ j, v j = 2 * v i)
    (heron : 16 * A ^ 2 = 4 * sideSq u v 0 * sideSq u v 1 -
      (sideSq u v 0 + sideSq u v 1 - sideSq u v 2) ^ 2)
    (hA : 0 < A)
    (acute : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      sideSq u v i < sideSq u v j + sideSq u v k)
    (short : ∀ i, sideSq u v i ≤ 1) :
    (∑ i, overlap (u i) (v i)) - 2 * overlap ((∑ i, u i) / 2) ((∑ i, v i) / 2) =
      1 - 2 * A := by
  have exact_area (a b) : overlap (u a) (v b) = (1 - u a) * (1 - v b) := by
    have u₁ : u a ≤ 1 := le_of_sq_le_sq
      (by linarith only [show u a ^ 2 + v a ^ 2 ≤ 1 from short a, sq_nonneg (v a)]) zero_le_one
    have v₁ : v b ≤ 1 := le_of_sq_le_sq
      (by linarith only [show u b ^ 2 + v b ^ 2 ≤ 1 from short b, sq_nonneg (u b)]) zero_le_one
    rw [overlap, max_eq_left (sub_nonneg.mpr u₁), max_eq_left (sub_nonneg.mpr v₁)]
  have h := acute_untruncated hu hv wu wv heron hA acute
  obtain ⟨i, hi⟩ := wu
  obtain ⟨j, hj⟩ := wv
  simp only [hi, hj, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), exact_area] at h ⊢
  exact h

end SquarePacking.Piercing.Planar
