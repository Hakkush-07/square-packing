module

public import SquarePacking.CubePacking.TwentyTwo.Sections
public import SquarePacking.CubePacking.TwentyTwo.WallMatrix

/-! # Four marked points in a square section near a wall -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

private theorem no_vertical_pair {R : Mat} (hr : IsFrame R) {u p q : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ margin R 0) (hp : 0 ≤ p) (hph : p ≤ halfDiagonal / 2)
    (hq : 0 ≤ q) (hqh : q ≤ halfDiagonal / 2) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (hj : 1 / 2 < |slab R u p q j|) (hk : 1 / 2 < |slab R u p (q - halfDiagonal) k|)
    (hl : 1 / 2 < |slab R u (p - halfDiagonal) q l|)
    (hl' : 1 / 2 < |slab R u (p - halfDiagonal) (q - halfDiagonal) l|) : False := by
  have ht : 0 ≤ halfDiagonal - q := by linarith only [hqh, half_pos]
  have hab : 1 / 2 < |slab R u (p - halfDiagonal) 0 l| := by
    by_contra! hh
    apply distinct_of_between hl hl' (slab_gap hr l (by nlinarith only [half_sq])) hh ht hq
      (by linarith only [half_pos])
    unfold slab; ring
  have h1 : 1 / 2 < |R 0 l| * u + |R 1 l| * (halfDiagonal - p) := by
    unfold slab at hab
    simp only [mul_zero, add_zero] at hab
    have he := abs_add_le (R 0 l * u) (R 1 l * (p - halfDiagonal))
    rw [abs_mul, abs_mul, abs_of_nonneg hu,
      abs_of_nonpos (by linarith only [hph, half_pos] : p - halfDiagonal ≤ 0)] at he
    linarith only [he, hab]
  have hc := inside_diamond hr (show |u| ≤ margin R 0 by rwa [abs_of_nonneg hu])
    (v := p) (w := 0) (by simpa [abs_of_nonneg hp] using hph)
  have h2 := two_misses hr hjk hkl hlj hq (by linarith only [hqh, half_pos]) hc hj hk
  rw [abs_of_nonneg hu, abs_of_nonneg hp] at h2
  have hw := wall_bound hr hjk hkl hlj
  dsimp only at hw
  have hpos : 0 < |R 0 l| ∨ 0 < |R 1 l| := by
    by_contra! hh
    have ha := le_antisymm hh.1 (abs_nonneg _)
    have hb := le_antisymm hh.2 (abs_nonneg _)
    rw [ha, hb] at h1; linarith
  have he := mul_le_mul_of_nonneg_left hud (add_nonneg (sq_nonneg (|R 0 l|)) (sq_nonneg (|R 1 l|)))
  rcases hpos with ha | hb
  · nlinarith only [hw, he, mul_lt_mul_of_pos_left h1 ha,
      mul_le_mul_of_nonneg_left h2.le (abs_nonneg (R 1 l))]
  · nlinarith only [hw, he, mul_le_mul_of_nonneg_left h1.le (abs_nonneg (R 0 l)),
      mul_lt_mul_of_pos_left h2 hb]

private theorem missed {R : Mat} {u v w : ℝ} (h : ¬ Inside R u v w) :
    ∃ j, 1 / 2 < |slab R u v w j| := by simpa [Inside, slab] using h

private def swapYZ (R : Mat) : Mat := R.submatrix (Equiv.swap 1 2) (Equiv.refl Axis)

private theorem slab_swap (R : Mat) (u v w : ℝ) (j : Axis) :
    slab (swapYZ R) u v w j = slab R u w v j := by
  simp [slab, swapYZ, Equiv.swap_apply_def]; ring

theorem four_points {R : Mat} (hr : IsFrame R) {u p q : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ margin R 0) (hp : 0 ≤ p) (hph : p ≤ halfDiagonal / 2)
    (hq : 0 ≤ q) (hqh : q ≤ halfDiagonal / 2) :
    Inside R u p q ∨ Inside R u (p - halfDiagonal) q ∨ Inside R u p (q - halfDiagonal) ∨
    Inside R u (p - halfDiagonal) (q - halfDiagonal) := by
  by_contra! h
  obtain ⟨i, hi⟩ := missed h.1
  obtain ⟨j, hj⟩ := missed h.2.1
  obtain ⟨k, hk⟩ := missed h.2.2.1
  obtain ⟨l, hl⟩ := missed h.2.2.2
  have hd {v w : ℝ} (hd : |v| + |w| ≤ halfDiagonal / 2) (n : Axis) : |slab R u v w n| ≤ 1 / 2 :=
    inside_diamond hr (by rwa [abs_of_nonneg hu]) hd n
  have hsum : halfDiagonal / 2 < p + q := by
    by_contra! hh
    exact hi.not_ge (hd (by simpa only [abs_of_nonneg hp, abs_of_nonneg hq] using hh) i)
  have hdp : 0 ≤ halfDiagonal - p := by linarith only [hph, half_pos]
  have hdq : 0 ≤ halfDiagonal - q := by linarith only [hqh, half_pos]
  -- Four pairs have a captured point on their joining segment.
  have hij : i ≠ j := by
    rintro rfl
    apply distinct_of_between hi hj (slab_gap hr i (by nlinarith only [half_sq]))
      (hd (v := 0) (w := q) (by simpa [abs_of_nonneg hq] using hqh) i)
      hdp hp (by linarith only [half_pos])
    unfold slab; ring
  have hik : i ≠ k := by
    rintro rfl
    apply distinct_of_between hi hk (slab_gap hr i (by nlinarith only [half_sq]))
      (hd (v := p) (w := 0) (by simpa [abs_of_nonneg hp] using hph) i)
      hdq hq (by linarith only [half_pos])
    unfold slab; ring
  have hil : i ≠ l := by
    rintro rfl
    have hd' : |(0 : ℝ)| + |q - p| ≤ halfDiagonal / 2 := by
      rw [abs_zero, zero_add, abs_le]; constructor <;> linarith
    apply distinct_of_between hi hl (slab_gap hr i (by nlinarith only [half_sq])) (hd hd' i)
      hdp hp (by linarith only [half_pos])
    unfold slab; ring
  have hjk : j ≠ k := by
    rintro rfl
    have hd' : |(0 : ℝ)| + |p + q - halfDiagonal| ≤ halfDiagonal / 2 := by
      rw [abs_zero, zero_add, abs_le]; constructor <;> linarith
    apply distinct_of_between hj hk (slab_gap hr j (by nlinarith only [half_sq])) (hd hd' j)
      hp hdp (by linarith only [half_pos])
    unfold slab; ring
  have choice : l = j ∨ l = k := by
    revert hij hik hil hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  rcases choice with rfl | rfl
  · exact no_vertical_pair hr hu hud hp hph hq hqh hik hjk.symm hij.symm hi hk hj hl
  · have hr' : IsFrame (swapYZ R) := hr.reindex _ _
    have hw : margin (swapYZ R) 0 = margin R 0 := by
      unfold margin swapYZ
      rw [width_reindex]
      rfl
    apply no_vertical_pair hr' hu (hw ▸ hud) hq hqh hp hph hij hjk hik.symm
    all_goals simpa only [slab_swap] using ‹_›

end SquarePacking.CubePacking.TwentyTwo
