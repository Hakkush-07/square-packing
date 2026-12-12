module

public import SquarePacking.CubePacking.TwentyTwo.Rotation
public import SquarePacking.CubePacking.TwentyTwo.ZeroBounds

/-! # The inner box and the algebraic half-unit chord estimate -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

theorem other_axes (i : Axis) : ∃ j k : Axis, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  revert i; decide

def columns (R : Mat) (j k l : Axis) : Mat := fun i => ![R i j, R i k, R i l]

theorem IsFrame.columns {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) : IsFrame (columns R j k l) := by
  apply frame_of_rows
  intro i t
  simpa [TwentyTwo.columns, Fin.sum_univ_three] using
    (sum_three (f := fun n => R i n * R t n) hjk hkl hlj).symm.trans (hr.rows i t)

theorem width_columns (R : Mat) {j k l : Axis} (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (i : Axis) : width (columns R j k l) i = width R i := by
  simpa [width, columns, Fin.sum_univ_three] using
    (sum_three (f := fun n => |R i n|) hjk hkl hlj).symm

private theorem inner_last (R : Mat) (hr : IsFrame R) :
    2 * ((∑ i, |R i 2|) - 1) ≤ linearScore R (fun i => |R i 2|) := by
  let w := fun i : Axis => |R i 2|
  obtain ⟨M, hm, hcol, hmin, i, hi⟩ := reduce_to_zero R hr w (b := 0) le_rfl (by
    intro M hm hj hn
    have hex : ∃ i, R i 2 ≠ 0 := by
      by_contra! ha
      simpa [ha] using hr.col_sq 2
    obtain ⟨i, hi⟩ := hex
    simp only [zero_mul, mul_zero]
    apply Finset.sum_pos'
    · exact fun k _ => mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · exact ⟨i, Finset.mem_univ _, mul_pos (abs_pos.mpr hi)
        (add_pos (abs_pos.mpr (hn i).1) (abs_pos.mpr (hn i).2))⟩)
  obtain ⟨k, t, hik, hkt, hti⟩ := other_axes i
  have he : 2 * ((∑ n, |M n 2|) - 1) ≤ linearScore M (fun n => |M n 2|) := by
    rcases hi with hz | hz
    · exact zero_inner hm hik hkt hti (l := 1) (by decide) (by decide) (by decide) hz
    · simpa only [linearScore, add_comm (|M _ 1|) (|M _ 0|)] using
        zero_inner hm hik hkt hti (l := 0) (m := 2) (by decide) (by decide) (by decide) hz
  simp only [score, zero_mul, sub_zero, w] at hmin
  simpa only [hcol] using he.trans (by simpa only [hcol] using hmin)

theorem inner_column {R : Mat} (hr : IsFrame R) (l : Axis) :
    ∑ i, |R i l| * margin R i ≤ 1 / 2 := by
  obtain ⟨j, k, hlj, hjk, hkl⟩ := other_axes l
  have hh := inner_last (columns R j k l) (hr.columns hjk hkl hlj)
  have hs := hr.col_sq l
  simp [columns, linearScore, Fin.sum_univ_three] at hh
  unfold margin width
  simp only [Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three, sum_three hjk hkl hlj, sum_three hjk hkl hlj, sum_three hjk hkl hlj]
  nlinarith only [hh, hs, sq_abs (R 0 l), sq_abs (R 1 l), sq_abs (R 2 l)]

theorem inside_inner {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hu : |u| ≤ margin R 0) (hv : |v| ≤ margin R 1) (hw : |w| ≤ margin R 2) :
    Inside R u v w := by
  intro l
  have hc := inner_column hr l
  rw [Fin.sum_univ_three] at hc
  calc
    _ ≤ (|R 0 l * u| + |R 1 l * v|) + |R 2 l * w| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul]
      exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hw (abs_nonneg _))).trans hc

private def chordWeights (R : Mat) : Axis → ℝ := ![|R 1 2|, |R 0 2|, 1]

/-- If the sum of the two axial components is at least one, the
cofactor bound alone proves the full chord inequality. -/
private theorem large_sum {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 1 ≤ x + y) (hu : x ^ 2 + y ^ 2 ≤ 1)
    (he : a ^ 2 + b ^ 2 = x ^ 2 + y ^ 2) :
    2 * (a + b) - 2 * a * b ≤ 2 * (x + y) - 2 * sharpLength * x * y := by
  have ht : x + y ≤ rootTwo := by
    apply (sq_le_sq₀ (add_nonneg hx hy) root_pos.le).mp
    nlinarith only [hu, root_sq, sq_nonneg (x - y)]
  have h := mul_le_mul_of_nonneg_right (sharp_factor ht) (sub_nonneg.mpr hs)
  have hh := mul_nonneg (show 0 ≤ 1 - sharpLength by linarith only [sharp_bounds.2])
    (sub_nonneg.mpr hu)
  nlinarith only [he, h, hh, sq_nonneg (a + b - 1)]

private theorem chord_score (R : Mat) :
    (2 * (|R 1 2| * margin R 0 + |R 0 2| * margin R 1) ≤ |R 2 0| + |R 2 1| -
        2 * sharpLength * |R 2 0| * |R 2 1|) ↔
    2 * (|R 0 2| + |R 1 2|) - 2 * |R 0 2| * |R 1 2| ≤
      score R (chordWeights R) (2 * sharpLength) := by
  have w₀ : chordWeights R 0 = |R 1 2| := rfl
  have w₁ : chordWeights R 1 = |R 0 2| := rfl
  have w₂ : chordWeights R 2 = 1 := rfl
  simp only [score, linearScore, margin, width, Fin.sum_univ_three, w₀, w₁, w₂, one_mul]
  constructor <;> intro hh <;> linarith

private theorem chord_last (R : Mat) (hr : IsFrame R) :
    2 * (|R 1 2| * margin R 0 + |R 0 2| * margin R 1) ≤ |R 2 0| + |R 2 1| -
        2 * sharpLength * |R 2 0| * |R 2 1| := by
  apply (chord_score R).mpr
  by_contra! hbad
  obtain ⟨M, hm, hc, hmin, i, hi⟩ :=
    reduce_to_zero_of_min R hr (chordWeights R) (b := 2 * sharpLength)
      (by linarith only [sharp_bounds.1]) (by
    intro M hm hc hmin hn
    have aux (j k : Axis) (hjk : j ≠ k) (hk : k ≠ 2) (hj : (2 : Axis) ≠ j) :
        |M 2 k| ≤ |M 0 j| * |M 1 2| + |M 0 2| * |M 1 j| := by
      rw [← hm.minor (i := 0) (k := 1) (by decide) (by decide) (by decide) hj.symm hk.symm hjk.symm]
      simpa [abs_mul] using abs_sub (M 0 j * M 1 2) (M 0 2 * M 1 j)
    have h0 := aux 0 1 (by decide) (by decide) (by decide)
    have h1 := aux 1 0 (by decide) (by decide) (by decide)
    have hl : 2 * (|M 2 0| + |M 2 1|) ≤ linearScore M (chordWeights R) := by
      simp [linearScore, chordWeights, Fin.sum_univ_three, ← hc]
      linarith only [h0, h1]
    rcases le_total 1 (|M 2 0| + |M 2 1|) with h | h
    · have hs := hm.row_sq 2
      have he := hm.col_sq 2
      rw [Fin.sum_univ_three] at hs he
      have hg := large_sum (a := |M 0 2|) (b := |M 1 2|) (abs_nonneg _) (abs_nonneg _) h
        (by rw [sq_abs, sq_abs]; linarith only [hs, sq_nonneg (M 2 2)])
        (by simp only [sq_abs]; linarith only [hs, he])
      simp only [hc] at hg
      have hf := hmin.trans_lt hbad
      unfold score at hf
      linarith only [hl, hg, hf]
    have hp := add_pos (abs_pos.mpr (hn 2).1) (abs_pos.mpr (hn 2).2)
    nlinarith only [hl, hp, mul_le_mul_of_nonneg_left h hp.le, sq_nonneg (|M 2 0| - |M 2 1|),
      mul_le_mul_of_nonneg_right sharp_bounds.2 (mul_nonneg (abs_nonneg (M 2 0))
        (abs_nonneg (M 2 1)))])
  have he (j k : Axis) (hjk : j ≠ k) (hk : k ≠ 2) (hj : (2 : Axis) ≠ j) (hz : M i j = 0) :
      2 * (|M 1 2| * margin M 0 + |M 0 2| * margin M 1) ≤
        |M 2 j| + |M 2 k| - 2 * sharpLength * |M 2 j| * |M 2 k| := by
    fin_cases i
    · exact zero_chord_side_sharp hm (i := 0) (k := 1) (t := 2)
        (by decide) (by decide) (by decide) hjk hk hj hz
    · simpa only [add_comm (|M 0 2| * _) (|M 1 2| * _)] using
        zero_chord_side_sharp hm (i := 1) (k := 0) (t := 2)
          (by decide) (by decide) (by decide) hjk hk hj hz
    · change M 2 j = 0 at hz
      simpa only [hz, abs_zero, mul_zero, zero_mul] using
        zero_chord_axis hm (i := 2) (k := 0) (t := 1)
          (by decide) (by decide) (by decide) hjk hk hj hz
  have hM : 2 * (|M 1 2| * margin M 0 + |M 0 2| * margin M 1) ≤
      |M 2 0| + |M 2 1| - 2 * sharpLength * |M 2 0| * |M 2 1| := by
    rcases hi with hz | hz
    · exact he 0 1 (by decide) (by decide) (by decide) hz
    · simpa only [add_comm (|M 2 1|), mul_right_comm _ (|M 2 1|) (|M 2 0|)] using
        he 1 0 (by decide) (by decide) (by decide) hz
  apply hbad.not_ge
  have hW : chordWeights R = chordWeights M := by simp [chordWeights, hc]
  rw [hW] at hmin ⊢
  exact (by simpa only [hc] using (chord_score M).mp hM : _ ≤ _).trans hmin

theorem sharp_chord_bound {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    2 * (|R 1 l| * margin R 0 + |R 0 l| * margin R 1) ≤ |R 2 j| + |R 2 k| -
      2 * sharpLength * |R 2 j| * |R 2 k| := by
  have h := chord_last (columns R j k l) (hr.columns hjk hkl hlj)
  simpa [margin, width_columns R hjk hkl hlj, columns] using h

theorem chord_bound {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    2 * (|R 1 l| * margin R 0 + |R 0 l| * margin R 1) ≤ |R 2 j| + |R 2 k| - |R 2 j| * |R 2 k| := by
  have hh := sharp_chord_bound hr hjk hkl hlj
  have hp := mul_nonneg (abs_nonneg (R 2 j)) (abs_nonneg (R 2 k))
  nlinarith only [hh, hp, mul_le_mul_of_nonneg_right sharp_bounds.1 hp]

end SquarePacking.CubePacking.TwentyTwo
