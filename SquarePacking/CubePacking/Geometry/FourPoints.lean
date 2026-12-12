module

public import SquarePacking.CubePacking.Geometry.Sections
public import SquarePacking.CubePacking.Geometry.WallMatrix

/-! # Four marked points in a square section near a wall -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

/-- The wall inequality needed to rule out two misses along one edge
through the same slab, after the other two corners have been assigned. -/
def WallEstimate (t : ℝ) : Prop :=
  ∀ {R : Mat}, IsFrame R → ∀ {j k l : Axis}, j ≠ k → k ≠ l → l ≠ j →
    let a := |R 0 l|
    let b := |R 1 l|
    let x := |R 2 j|
    let y := |R 2 k|
    (a ^ 2 + b ^ 2) * margin R 0 + a * b * t ≤
      a / 2 + b * (x + y) / 2 - b * t * x * y

private theorem no_vertical_pair {t : ℝ} (ht : 0 < t) (htsq : t ^ 2 ≤ 1)
    (wall : WallEstimate t) {R : Mat} (hr : IsFrame R) {u p q : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ margin R 0) (hp : 0 ≤ p) (hph : p ≤ t / 2)
    (hq : 0 ≤ q) (hqh : q ≤ t / 2) (hc : Inside R u p 0) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (hj : 1 / 2 < |slab R u p q j|) (hk : 1 / 2 < |slab R u p (q - t) k|)
    (hl : 1 / 2 < |slab R u (p - t) q l|)
    (hl' : 1 / 2 < |slab R u (p - t) (q - t) l|) : False := by
  have htq : 0 ≤ t - q := by linarith only [hqh, ht]
  have hab : 1 / 2 < |slab R u (p - t) 0 l| := by
    by_contra! hh
    apply distinct_of_between hl hl' (slab_gap hr l (by nlinarith only [htsq])) hh htq hq
      (by linarith only [ht])
    unfold slab; ring
  have h1 : 1 / 2 < |R 0 l| * u + |R 1 l| * (t - p) := by
    unfold slab at hab
    simp only [mul_zero, add_zero] at hab
    have he := abs_add_le (R 0 l * u) (R 1 l * (p - t))
    rw [abs_mul, abs_mul, abs_of_nonneg hu,
      abs_of_nonpos (by linarith only [hph, ht] : p - t ≤ 0)] at he
    linarith only [he, hab]
  have h2 := two_misses hr hjk hkl hlj hq (by linarith only [hqh, ht]) hc hj hk
  rw [abs_of_nonneg hu, abs_of_nonneg hp] at h2
  have hw := wall hr hjk hkl hlj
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

/-- If all four points miss, some diagonal projects to more than one unit
on a slab violated at both ends. This can happen only above spacing √2/2. -/
theorem diagonal_gap_of_four_misses {t : ℝ} (ht : 0 < t) (htsq : t ^ 2 ≤ 1)
    (wall : WallEstimate t) {R : Mat} (hr : IsFrame R) {u p q : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ margin R 0) (hp : 0 ≤ p) (hph : p ≤ t / 2)
    (hq : 0 ≤ q) (hqh : q ≤ t / 2)
    (hd : ∀ {v w : ℝ}, |v| + |w| ≤ t / 2 → Inside R u v w)
    (h₁ : ¬Inside R u p q) (h₂ : ¬Inside R u (p - t) q)
    (h₃ : ¬Inside R u p (q - t)) (h₄ : ¬Inside R u (p - t) (q - t)) :
    ∃ j : Axis, (1 / 2 < |slab R u p q j| ∧ 1 / 2 < |slab R u (p - t) (q - t) j| ∧
        1 < |slab R u p q j - slab R u (p - t) (q - t) j|) ∨
      (1 / 2 < |slab R u (p - t) q j| ∧ 1 / 2 < |slab R u p (q - t) j| ∧
        1 < |slab R u (p - t) q j - slab R u p (q - t) j|) := by
  by_contra hn
  obtain ⟨i, hi⟩ := missed h₁
  obtain ⟨j, hj⟩ := missed h₂
  obtain ⟨k, hk⟩ := missed h₃
  obtain ⟨l, hl⟩ := missed h₄
  have hsum : t / 2 < p + q := by
    by_contra! hh
    exact hi.not_ge (hd (v := p) (w := q)
      (by simpa only [abs_of_nonneg hp, abs_of_nonneg hq] using hh) i)
  have hdp : 0 ≤ t - p := by linarith only [hph, ht]
  have hdq : 0 ≤ t - q := by linarith only [hqh, ht]
  have hp0 := hd (v := p) (w := 0) (by simpa [abs_of_nonneg hp] using hph)
  have h0q := hd (v := 0) (w := q) (by simpa [abs_of_nonneg hq] using hqh)
  -- Four pairs have a captured point on their joining segment.
  have hij : i ≠ j := by
    rintro rfl
    apply distinct_of_between hi hj (slab_gap hr i (by nlinarith only [htsq])) (h0q i)
      hdp hp (by linarith only [ht])
    unfold slab; ring
  have hik : i ≠ k := by
    rintro rfl
    apply distinct_of_between hi hk (slab_gap hr i (by nlinarith only [htsq])) (hp0 i)
      hdq hq (by linarith only [ht])
    unfold slab; ring
  have hil : i ≠ l := by
    rintro rfl
    have hd' : |(0 : ℝ)| + |q - p| ≤ t / 2 := by
      rw [abs_zero, zero_add, abs_le]; constructor <;> linarith
    have gap : |slab R u p q i - slab R u (p - t) (q - t) i| ≤ 1 :=
      le_of_not_gt fun h => hn ⟨i, Or.inl ⟨hi, hl, h⟩⟩
    apply distinct_of_between hi hl gap (hd hd' i)
      hdp hp (by linarith only [ht])
    unfold slab; ring
  have hjk : j ≠ k := by
    rintro rfl
    have hd' : |(0 : ℝ)| + |p + q - t| ≤ t / 2 := by
      rw [abs_zero, zero_add, abs_le]; constructor <;> linarith
    have gap : |slab R u (p - t) q j - slab R u p (q - t) j| ≤ 1 :=
      le_of_not_gt fun h => hn ⟨j, Or.inr ⟨hj, hk, h⟩⟩
    apply distinct_of_between hj hk gap (hd hd' j)
      hp hdp (by linarith only [ht])
    unfold slab; ring
  have choice : l = j ∨ l = k := by
    revert hij hik hil hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  rcases choice with rfl | rfl
  · exact no_vertical_pair ht htsq wall hr hu hud hp hph hq hqh hp0
      hik hjk.symm hij.symm hi hk hj hl
  · have hr' : IsFrame (swapYZ R) := hr.reindex _ _
    have hw : margin (swapYZ R) 0 = margin R 0 := by
      unfold margin swapYZ
      rw [width_reindex]
      rfl
    have hc : Inside (swapYZ R) u q 0 := by
      intro n
      change |slab (swapYZ R) u q 0 n| ≤ 1 / 2
      rw [slab_swap]
      exact h0q n
    apply no_vertical_pair ht htsq wall hr' hu (hw ▸ hud) hq hqh hp hph hc hij hjk hik.symm
    all_goals simpa only [slab_swap] using ‹_›

theorem four_points {R : Mat} (hr : IsFrame R) {u p q : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ margin R 0) (hp : 0 ≤ p) (hph : p ≤ halfDiagonal / 2)
    (hq : 0 ≤ q) (hqh : q ≤ halfDiagonal / 2) :
    Inside R u p q ∨ Inside R u (p - halfDiagonal) q ∨ Inside R u p (q - halfDiagonal) ∨
    Inside R u (p - halfDiagonal) (q - halfDiagonal) := by
  by_contra! h
  have wall : WallEstimate halfDiagonal := by
    intro R hr j k l hjk hkl hlj
    exact wall_bound hr hjk hkl hlj
  have hd {v w : ℝ} (h : |v| + |w| ≤ halfDiagonal / 2) : Inside R u v w :=
    inside_diamond hr (by rwa [abs_of_nonneg hu]) h
  obtain ⟨i, hg | hg⟩ := diagonal_gap_of_four_misses half_pos (by linarith only [half_sq]) wall hr
    hu hud hp hph hq hqh hd h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact hg.2.2.not_ge (slab_gap hr i (by linarith only [half_sq]))
  · exact hg.2.2.not_ge (slab_gap hr i (by linarith only [half_sq]))

end SquarePacking.CubePacking.TwentyTwo
