module

public import SquarePacking.CubePacking.TwentyTwo.FourPoints

/-! # The twenty-one points and the four possible positions of a tile centre -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

/-- Digits 0, 1, 2 encode offsets -1/2, 0, 1/2 from the container centre. -/
def offset (i : Axis) : ℝ := ![-(1 / 2 : ℝ), 0, 1 / 2] i

def allowed (v : Axis → Axis) : Prop := (∑ i, if v i = 1 then 0 else 1 : ℕ) ≠ 1

instance (v : Axis → Axis) : Decidable (allowed v) := inferInstanceAs (Decidable (_ ≠ 1))

abbrev Mark := {v : Axis → Axis // allowed v}

theorem card_marks : Fintype.card Mark = 21 := by decide +kernel

def point (m : Mark) : Point3 := fun i => 3 / 2 + offset (m.val i)

/-- Distinct codes give distinct physical points. -/
theorem point_injective : Function.Injective point := by
  have ho : Function.Injective offset := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [offset]
  intro a b hab
  apply Subtype.ext
  funext i
  apply ho
  exact add_left_cancel (congrFun hab i : 3 / 2 + offset (a.val i) = 3 / 2 + offset (b.val i))

private def captures (R : Mat) (x y z : ℝ) := ∃ m : Mark,
  Inside R (x - offset (m.val 0)) (y - offset (m.val 1)) (z - offset (m.val 2))

private theorem use_digits {R : Mat} {x y z : ℝ} (i j k : Axis) (h : allowed ![i, j, k])
    (hp : Inside R (x - offset i) (y - offset j) (z - offset k)) : captures R x y z :=
  ⟨⟨![i, j, k], h⟩, hp⟩

private def turn : Mat :=
  ![![1, 0, 0], ![0, -halfDiagonal, -halfDiagonal], ![0, -halfDiagonal, halfDiagonal]]

private theorem turn_frame : IsFrame turn := by
  apply frame_of_rows
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turn, Fin.sum_univ_three] <;> nlinarith only [half_sq]

private theorem turn_mul {R : Mat} (hr : IsFrame R) : IsFrame (turn * R) := by
  unfold IsFrame at hr ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hr, Matrix.one_mul]
  exact turn_frame

private theorem turn_width (R : Mat) : width (turn * R) 0 = width R 0 := by
  unfold width
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change ∑ k, turn 0 k * R k j = R 0 j
  simp [turn, Fin.sum_univ_three]

private theorem turn_inside {R : Mat} {u p q : ℝ} (h : Inside (turn * R) u p q) :
    Inside R u (-halfDiagonal * (p + q)) (-halfDiagonal * (p - q)) := by
  intro j
  have he := h j
  convert he using 2
  change _ = (∑ k, turn 0 k * R k j) * u + (∑ k, turn 1 k * R k j) * p + (∑ k, turn 2 k * R k j) * q
  simp [turn, Fin.sum_univ_three]; ring

/-- The four edge midpoints on the near face. -/
theorem diamond_edges {R : Mat} (hr : IsFrame R) {x y z : ℝ}
    (hux : 0 ≤ x - 1 / 2) (hud : x - 1 / 2 ≤ margin R 0) (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyz : y + z ≤ 1 / 2) :
    Inside R (x - 1 / 2) (y - 1 / 2) z ∨ Inside R (x - 1 / 2) y (z + 1 / 2) ∨
    Inside R (x - 1 / 2) y (z - 1 / 2) ∨ Inside R (x - 1 / 2) (y + 1 / 2) z := by
  let p := halfDiagonal * (1 / 2 - y - z)
  let q := halfDiagonal * (1 / 2 - y + z)
  have hp : 0 ≤ p := mul_nonneg half_pos.le (by linarith)
  have hq : 0 ≤ q := mul_nonneg half_pos.le (by linarith)
  have hph : p ≤ halfDiagonal / 2 := by
    dsimp [p]; nlinarith only [mul_nonneg half_pos.le (show 0 ≤ y + z by linarith)]
  have hqh : q ≤ halfDiagonal / 2 := by
    dsimp [q]; nlinarith only [mul_nonneg half_pos.le (sub_nonneg.mpr hzy)]
  have hh := four_points (turn_mul hr) hux (by simpa [margin, turn_width] using hud) hp hph hq hqh
  have hy := congrArg (fun t : ℝ => y * t) half_sq
  have hz' := congrArg (fun t : ℝ => z * t) half_sq
  rcases hh with h | h | h | h
  · left
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']
  · right; left
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']
  · right; right; left
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']
  · right; right; right
    convert turn_inside h using 1 <;> dsimp [p, q] <;> nlinarith only [half_sq, hy, hz']

private theorem diamond_marks {R : Mat} (hr : IsFrame R) {x y z : ℝ}
    (hux : 0 ≤ x - 1 / 2) (hud : x - 1 / 2 ≤ margin R 0) (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyz : y + z ≤ 1 / 2) : captures R x y z := by
  rcases diamond_edges hr hux hud hz hzy hyz with h | h | h | h
  · apply use_digits 2 2 1 (by decide)
    simpa [offset] using h
  · apply use_digits 2 1 0 (by decide)
    simpa [offset, sub_neg_eq_add] using h
  · apply use_digits 2 1 2 (by decide)
    simpa [offset] using h
  · apply use_digits 2 0 1 (by decide)
    simpa [offset, sub_neg_eq_add] using h

private theorem central_marks {R : Mat} (hr : IsFrame R) {x y z : ℝ} (hz : 0 ≤ z)
    (hzy : z ≤ y) (hyx : y ≤ x) (hx : x ≤ 1 / 2) : captures R x y z := by
  have hy := hz.trans hzy
  have hzz := mul_self_le_mul_self hz hzy
  by_cases hsum : x + y ≤ 1 / 2
  · apply use_digits 1 1 1 (by decide)
    apply inside_ball hr
    change (x - 0) ^ 2 + (y - 0) ^ 2 + (z - 0) ^ 2 ≤ 1 / 4
    nlinarith only [hzz, mul_le_mul_of_nonneg_right hyx hy, mul_nonneg (hy.trans hyx) hy,
      mul_self_le_mul_self (add_nonneg (hy.trans hyx) hy) hsum]
  · apply use_digits 2 2 1 (by decide)
    apply inside_ball hr
    change (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 + (z - 0) ^ 2 ≤ 1 / 4
    have hl : 1 / 2 - x ≤ y := by linarith
    have hr' : 1 / 2 - x ≤ 1 / 2 - y := by linarith
    have hh := mul_le_mul hl hr' (sub_nonneg.mpr hx) hy
    nlinarith only [hh, hzz, mul_nonneg hy (sub_nonneg.mpr (hyx.trans hx))]

/-- After reflecting and sorting the centre coordinates, the number outside the
central unit cube determines which marks can be used. -/
theorem sorted_marks {R : Mat} (hr : IsFrame R) {v : Axis → ℝ} (hz : 0 ≤ v 2)
    (hzy : v 2 ≤ v 1) (hyx : v 1 ≤ v 0) (hd : ∀ i, v i ≤ 1 / 2 + margin R i) :
    ∃ m : Mark, Inside R (v 0 - offset (m.val 0)) (v 1 - offset (m.val 1))
      (v 2 - offset (m.val 2)) := by
  change captures R (v 0) (v 1) (v 2)
  by_cases hx : v 0 ≤ 1 / 2
  · exact central_marks hr hz hzy hyx hx
  have hu (i : Axis) (hi : 1 / 2 ≤ v i) : |v i - 1 / 2| ≤ margin R i := by
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]; linarith only [hd i]
  have hux := hu 0 (le_of_not_ge hx)
  by_cases hy : v 1 ≤ 1 / 2
  · by_cases hsum : v 1 + v 2 ≤ 1 / 2
    · exact diamond_marks hr (by linarith) (by linarith only [hd 0]) hz hzy hsum
    have hyq : 0 ≤ 1 / 2 - v 1 := sub_nonneg.mpr hy
    have hyy : 1 / 2 - v 1 ≤ 1 / 4 := by linarith
    have he := mul_self_le_mul_self hyq hyy
    rcases le_total (v 2) (1 / 4) with h | h
    · apply use_digits 2 2 1 (by decide)
      apply inside_disk hr hux
      change (v 1 - 1 / 2) ^ 2 + (v 2 - 0) ^ 2 ≤ 1 / 8
      nlinarith only [he, mul_self_le_mul_self hz h]
    · apply use_digits 2 2 2 (by decide)
      apply inside_disk hr hux
      change (v 1 - 1 / 2) ^ 2 + (v 2 - 1 / 2) ^ 2 ≤ 1 / 8
      have ht : 1 / 2 - v 2 ≤ 1 / 4 := by linarith
      nlinarith only [he, mul_self_le_mul_self (sub_nonneg.mpr (hzy.trans hy)) ht]
  have huy := hu 1 (le_of_not_ge hy)
  by_cases ht : v 2 ≤ 1 / 2
  · rcases chord_hits hr hux huy hz ht with h | h
    · apply use_digits 2 2 1 (by decide)
      change Inside R (v 0 - 1 / 2) (v 1 - 1 / 2) (v 2 - 0)
      simpa only [sub_zero] using h
    · exact use_digits 2 2 2 (by decide) h
  exact use_digits 2 2 2 (by decide) (inside_inner hr hux huy (hu 2 (le_of_not_ge ht)))

end SquarePacking.CubePacking.TwentyTwo
