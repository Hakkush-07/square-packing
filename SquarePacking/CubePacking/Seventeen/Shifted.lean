module

public import SquarePacking.CubePacking.Seventeen.Chord

/-! # Unit chords after reducing both transverse margins by one tenth

Combine the half-unit chord bound with the two cofactor inequalities.
The second bound only has to work when 5xy ≥ a+b, where x,y are the
vertical components and a,b are the other entries in the remaining column.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

private theorem shifted_scalar {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ^ 2 + y ^ 2 ≤ 1) (he : a ^ 2 + b ^ 2 = x ^ 2 + y ^ 2)
    (hs : a + b ≤ 5 * x * y) :
    9 / 10 * (a + b) - a * b ≤ x + y - x * y := by
  suffices h : 9 / 10 * (a + b) - (a + b) ^ 2 / 2 ≤ x + y - (x + y) ^ 2 / 2 by
    linarith only [he, h]
  rcases le_total (x + y) (3 / 5) with h | h
  · have h₁ := mul_le_mul_of_nonneg_left h (add_nonneg hx hy)
    nlinarith only [hs, h₁, sq_nonneg (x - y), sq_nonneg (a + b), hx, hy]
  · have h₂ : x + y ≤ 143 / 100 := by
      nlinarith only [hxy, sq_nonneg (x - y), sq_nonneg (x + y - 143 / 100)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂),
      sq_nonneg (a + b - 9 / 10), h₂]

private theorem cofactor {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    |R 2 j| ≤ |R 0 l| * |R 1 k| + |R 0 k| * |R 1 l| := by
  rw [← hr.minor (i := 0) (k := 1) (by decide) (by decide) (by decide)
    hkl.symm hjk.symm hlj.symm]
  simpa only [abs_mul] using abs_sub (R 0 l * R 1 k) (R 0 k * R 1 l)

theorem shifted_bound {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    |R 1 l| * (margin R 0 - 1 / 10) + |R 0 l| * (margin R 1 - 1 / 10) ≤
      (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k| := by
  rcases le_total (5 * |R 2 j| * |R 2 k|) (|R 0 l| + |R 1 l|) with h | h
  · linarith only [h, chord_bound hr hjk hkl hlj]
  have hr₂ := hr.row_sq 2
  have hc := hr.col_sq l
  rw [sum_three hjk hkl hlj] at hr₂
  rw [Fin.sum_univ_three] at hc
  have hn := shifted_scalar (abs_nonneg _) (abs_nonneg _)
    (by rw [sq_abs, sq_abs]; linarith only [hr₂, sq_nonneg (R 2 l)])
    (by simp only [sq_abs]; linarith only [hr₂, hc]) h
  have hw (i : Axis) : width R i = |R i j| + |R i k| + |R i l| := by
    unfold width
    rw [sum_three hjk hkl hlj]
  rw [margin, margin, hw, hw]
  linarith only [hn, cofactor hr hjk hkl hlj, cofactor hr hjk.symm hlj.symm hkl.symm]

theorem shifted_chord_hits {R : Mat} (hr : IsFrame R) {u v t : ℝ}
    (hu : |u| ≤ margin R 0 - 1 / 10) (hv : |v| ≤ margin R 1 - 1 / 10)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Inside R u v t ∨ Inside R u v (t - 1) := by
  apply chord_hits_of_bound hr _ _ ht ht'
  · exact inside_inner hr (by linarith) (by linarith) (by simpa using hr.margin_nonneg 2)
  · intro j k l hjk hkl hlj
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))) (shifted_bound hr hjk hkl hlj)

/-- The shifted unit-chord lemma shared by the 19-, 18- and 17-cube arguments. -/
theorem shifted_chord {R : Mat} (hr : IsFrame R) {u v : ℝ}
    (hu : |u| ≤ margin R 0 - 1 / 10) (hv : |v| ≤ margin R 1 - 1 / 10) :
    ∃ a : ℝ, 0 ∈ Set.Icc a (a + 1) ∧ ∀ z ∈ Set.Icc a (a + 1), Inside R u v z := by
  apply chord_of_hits _ (fun _ => shifted_chord_hits hr hu hv)
  exact inside_inner hr (by linarith) (by linarith) (by simpa using hr.margin_nonneg 2)

end SquarePacking.CubePacking.Seventeen
