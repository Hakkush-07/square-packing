module

public import SquarePacking.CubePacking.Geometry.DiskBounds
public import SquarePacking.CubePacking.Geometry.UnitChord

/-! # Chords for a single pair and for two parallel pairs of marks -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.SideThree.Twenty

open CubePacking.TwentyTwo CubePacking.Nineteen CubePacking.Seventeen

theorem inset_chord {R : Mat} (hr : IsFrame R) {u v t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : u ^ 2 + v ^ 2 ≤ (2071 / 10000 : ℝ) ^ 2 ∨
      (|u| ≤ margin R 0 - 86 / 1000 ∧ |v| ≤ margin R 1 - 86 / 1000)) :
    Inside R u v t ∨ Inside R u v (t - 1) := by
  rcases h with hd | ⟨hu, hv⟩
  · have hb : 2071 / 10000 ≤ (rootTwo - 1) / 2 := by nlinarith only [root_sq, root_pos]
    exact unit_chord_hits hr (hd.trans (pow_le_pow_left₀ (by norm_num) hb 2)) ht ht'
  refine chord_hits_of_bound hr (inside_inner hr (by linarith) (by linarith)
    (by simpa using hr.margin_nonneg 2)) ?_ ht ht'
  intro j k l hj hk hl
  have row := hr.row_sq 2
  have col := hr.col_sq l
  rw [sum_three hj hk hl] at row
  rw [Fin.sum_univ_three] at col
  have aux (i : Fin 3) : R i l ^ 2 ≤ |R i l| := by
    rw [← sq_abs]
    exact sq_le (abs_nonneg _) (hr.entry_le i l)
  have hxy : 2 * (|R 2 j| * |R 2 k|) ≤ |R 0 l| + |R 1 l| := by
    nlinarith only [row, col, aux 0, aux 1, sq_abs (R 2 j), sq_abs (R 2 k),
      sq_nonneg (|R 2 j| - |R 2 k|)]
  linarith only [hxy, sharp_chord_bound hr hj hk hl,
    mul_le_mul_of_nonneg_right sharp_bounds.1
      (mul_nonneg (abs_nonneg (R 2 j)) (abs_nonneg (R 2 k))),
    mul_le_mul_of_nonneg_left hu (abs_nonneg (R 1 l)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (R 0 l))]

/-- The width checker bounds one strip at a time and then each pair.
The determinant vanishes when the two indices coincide. -/
def WidthChecks : Prop :=
  ∀ R : Mat, IsFrame R → ∃ M : Fin 3 → ℝ,
    (∀ j k i, j ≠ k → k ≠ i → i ≠ j →
      M i = (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k|) ∧
    (∀ i, max (1 / 5) (margin R 0 - 1 / 10) * |R 1 i| ≤ M i) ∧
    ∀ i j, max (1 / 5) (margin R 0 - 1 / 10) * |R 1 i * R 0 j - R 1 j * R 0 i| +
      414 / 1000 * |R 0 i * R 0 j| ≤ M i * |R 0 j| + M j * |R 0 i|

private theorem violation_sign {a b v m : ℝ} (h : |a| ≤ m)
    (miss : m < |a - b * v|) (hv : 0 ≤ v) : (a - b * v) * b ≤ 0 := by
  rcases le_total 0 b with hb | hb
  · have hx := mul_nonneg hb hv
    exact mul_nonpos_of_nonpos_of_nonneg (by
      rcases lt_abs.mp miss with hm | hm <;> linarith [abs_le.mp h, abs_nonneg a]) hb
  · have hx := mul_nonpos_of_nonpos_of_nonneg hb hv
    exact mul_nonpos_of_nonneg_of_nonpos (by
      rcases lt_abs.mp miss with hm | hm <;> linarith [abs_le.mp h, abs_nonneg a]) hb

/-- If the two offsets straddle zero, failing both slabs would violate
the width bound for the two columns witnessing failure. -/
private theorem gap {a b x y u v m n : ℝ}
    (ha : |a| ≤ m) (hb : |b| ≤ n) (hu : u ≤ 0) (hv : 0 ≤ v)
    (hm : m < |a - x * u|) (hn : n < |b - y * v|) :
    m * |y| + n * |x| < |a * y - b * x| + (v - u) * |x * y| := by
  have hx : x ≠ 0 := by rintro rfl; simp at hm; exact hm.not_ge ha
  have hy : y ≠ 0 := by rintro rfl; simp at hn; exact hn.not_ge hb
  have h₁ := violation_sign ha (b := -x) (v := -u) (by simpa using hm) (neg_nonneg.mpr hu)
  have h₂ := violation_sign hb hn hv
  have hp : ((a - x * u) * y) * ((b - y * v) * x) ≤ 0 := by
    rw [show (a - x * u) * y * ((b - y * v) * x) = -((a- -x* -u)* -x) * ((b - y * v) * y) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h₁) h₂
  have he : |(a - x * u) * y| + |(b - y * v) * x| = |(a - x * u) * y - (b - y * v) * x| := by
    rcases mul_nonpos_iff.mp hp with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonpos h.2, abs_of_nonneg (sub_nonneg.mpr (h.2.trans h.1))]
      ring
    · rw [abs_of_nonpos h.1, abs_of_nonneg h.2, abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      ring
  refine (add_lt_add (mul_lt_mul_of_pos_right hm (abs_pos.mpr hy))
    (mul_lt_mul_of_pos_right hn (abs_pos.mpr hx))).trans_le ?_
  rw [← abs_mul, ← abs_mul, he,
    show (a - x * u) * y - (b - y * v) * x = a * y - b * x + (v - u) * (x * y) by ring]
  simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hu.trans hv))] using
    abs_add_le (a * y - b * x) ((v - u) * (x * y))

theorem strip_chords (checks : WidthChecks) {R : Mat} (hr : IsFrame R)
    {a u v t : ℝ} (ha : |a| ≤ max (1 / 5) (margin R 0 - 1 / 10))
    (hu : u ≤ 0) (hv : 0 ≤ v) (hw : v - u ≤ 414 / 1000)
    (hc : Inside R a u 0) (hc' : Inside R a v 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (Inside R a u t ∨ Inside R a u (t - 1)) ∨ (Inside R a v t ∨ Inside R a v (t - 1)) := by
  obtain ⟨M, he, hD, hpair⟩ := checks R hr
  have bad {x : ℝ} (h : Inside R a x 0) (h₁ : ¬Inside R a x t) (h₂ : ¬Inside R a x (t - 1)) :
      ∃ i, M i < |R 1 i * a - R 0 i * x| := by
    obtain ⟨j, k, i, hj, hk, hi, _, _, hj', hk'⟩ := missed_chord_axes hr ht ht' le_rfl h h₁ h₂
    exact ⟨i, by rw [he j k i hj hk hi]; simpa using two_misses_signed hr hj hk hi ht ht' h hj' hk'⟩
  by_contra! h
  obtain ⟨i, hi⟩ := bad hc h.1.1 h.1.2
  obtain ⟨j, hj⟩ := bad hc' h.2.1 h.2.2
  have low (k) : |R 1 k * a| ≤ M k := by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (hD k)
  have H := gap (low i) (low j) hu hv hi hj
  rw [show R 1 i * a * R 0 j - R 1 j * a * R 0 i = a * (R 1 i * R 0 j - R 1 j * R 0 i) by ring,
    abs_mul] at H
  exact H.not_ge ((add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _))).trans (hpair i j))

end SquarePacking.Piercing.SideThree.Twenty
