module

public import SquarePacking.CubePacking.TwentyTwo.Sections

/-! # Disk and rectangular sections for the nineteen-cube covering argument

In an arbitrary orthogonal frame the central range of each coordinate has a
transverse disk of radius 393 / 1000. Moving a tenth of a unit inward allows
radius 437 / 1000. A rectangular section allows offsets in two intrinsic
margins and a third offset of three tenths. Both bounds use polynomial
positivity on rational subdivisions.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking.Nineteen

open TwentyTwo

private theorem subdivision (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ (i : ℕ), i < n ∧ ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 < x + y ∧
      t = (i * y + (i + 1 : ℝ) * x) / (n * (x + y)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases ht'.eq_or_lt with rfl | h
  · refine ⟨n - 1, by omega, 1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp [ne_of_gt hn']
  let i := ⌊n * t⌋₊
  have hi : (i : ℝ) ≤ n * t := Nat.floor_le (mul_nonneg hn'.le ht)
  have hi' : n * t < i + 1 := Nat.lt_floor_add_one _
  have hin : (i : ℝ) < n := hi.trans_lt (mul_lt_of_lt_one_right hn' h)
  refine ⟨i, by exact_mod_cast hin, n * t - i, i + 1 - n * t,
    by linarith, by linarith, by linarith, ?_⟩
  apply (eq_div_iff (by nlinarith : (n : ℝ) * ((n * t - i) + (i + 1 - n * t)) ≠ 0)).mpr
  ring

set_option maxHeartbeats 1600000 in
-- Expanding the two quartics on all sixteen intervals exceeds the default tactic budget.
private theorem disk_polynomials {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 214 - 2000 * t + 6000 * t ^ 2 - 6000 * t ^ 3 + 1786 * t ^ 4 ∧
    0 ≤ 126 - 1600 * t + 6000 * t ^ 2 - 5600 * t ^ 3 + 1874 * t ^ 4 := by
  obtain ⟨i, hi, x, y, hx, hy, hs, rfl⟩ := subdivision 16 (by decide) ht ht'
  norm_num only [Nat.cast_ofNat]
  constructor <;> field_simp <;> interval_cases i <;> norm_num1 <;> ring_nf <;> positivity

private theorem disk_coefficients {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 1) :
    a * (2 - a - b) + 2 * (393 / 1000) * b ≤ 1 ∧
      a * (2 - 2 / 10 - a - b) + 2 * (437 / 1000) * b ≤ 1 := by
  let t := a / (1 + b)
  have hp : 0 < 1 + b := by linarith
  have ha' : a ≤ 1 := by nlinarith only [hn, sq_nonneg b, sq_nonneg (a - 1)]
  have ht : 0 ≤ t := div_nonneg ha hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hat : a = 2 * t / (1 + t ^ 2) := by
    dsimp [t]; field_simp; nlinarith only [hn, congrArg (fun z : ℝ => z * a) hn]
  have hbt : b = (1 - t ^ 2) / (1 + t ^ 2) := by
    dsimp [t]; field_simp; nlinarith only [hn, congrArg (fun z : ℝ => z * b) hn]
  obtain ⟨h₁, h₂⟩ := disk_polynomials ht ht'
  rw [hat, hbt]
  constructor <;> field_simp <;> linarith

private theorem inside_disk_of_coefficients {R : Mat} (hr : IsFrame R) {u v w e r : ℝ}
    (hu : |u| ≤ margin R 0 - e) (hr₀ : 0 ≤ r) (hd : v ^ 2 + w ^ 2 ≤ r ^ 2)
    (coeff : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 →
      a * (2 - 2 * e - a - b) + 2 * r * b ≤ 1) : Inside R u v w := by
  intro j
  let a := |R 0 j|
  let b := Real.sqrt (R 1 j ^ 2 + R 2 j ^ 2)
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b ^ 2 = R 1 j ^ 2 + R 2 j ^ 2 := Real.sq_sqrt (by positivity)
  have hc := hr.col_sq j
  rw [Fin.sum_univ_three] at hc
  have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a]; rw [sq_abs, hb₂]; linarith
  have hcross : |R 1 j * v + R 2 j * w| ≤ b * r := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hb hr₀)).mp
    rw [sq_abs, mul_pow]
    calc
      _ ≤ b ^ 2 * (v ^ 2 + w ^ 2) := by
        rw [hb₂]; nlinarith only [sq_nonneg (R 1 j * w - R 2 j * v)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  obtain ⟨k, l, hjk, hkl, hlj⟩ := other_axes j
  have hs := hr.row_sq 0
  rw [sum_three hjk hkl hlj] at hs
  have hrow : b ≤ |R 0 k| + |R 0 l| := by
    apply (sq_le_sq₀ hb (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    nlinarith only [hs, hc, hb₂, sq_abs (R 0 k), sq_abs (R 0 l),
      mul_nonneg (abs_nonneg (R 0 k)) (abs_nonneg (R 0 l))]
  have hwidth : a + b ≤ width R 0 := by
    unfold width; rw [sum_three hjk hkl hlj]; dsimp [a]; linarith
  have hrad : 2 * |u| ≤ 2 - 2 * e - a - b := by unfold margin at hu; linarith
  rw [add_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  nlinarith only [coeff a b ha hb hab, hcross, mul_le_mul_of_nonneg_left hrad ha,
    show |R 0 j| = a from rfl]

/-- The first disk in Lemma 3, for every orientation. -/
theorem inside_disk_393 {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hu : |u| ≤ margin R 0) (hd : v ^ 2 + w ^ 2 ≤ (393 / 1000 : ℝ) ^ 2) : Inside R u v w := by
  apply inside_disk_of_coefficients hr (e := 0) (by simpa using hu) (by norm_num) hd
  intro a b ha hb hn
  simpa using (disk_coefficients ha hb hn).1

/-- The enlarged disk in Lemma 3, including its small-offset alternative. -/
theorem inside_disk_437 {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hu : |u| ≤ max (1 / 10) (margin R 0 - 1 / 10))
    (hd : v ^ 2 + w ^ 2 ≤ (437 / 1000 : ℝ) ^ 2) : Inside R u v w := by
  rcases le_max_iff.mp hu with h | h
  · apply inside_ball hr
    nlinarith [sq_abs u, sq_le_sq₀ (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 1 / 10) |>.mpr h]
  · apply inside_disk_of_coefficients hr h (by norm_num) hd
    intro a b ha hb hn
    simpa [div_eq_mul_inv] using (disk_coefficients ha hb hn).2

private theorem quadrant_param {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hn : p ^ 2 + t ^ 2 = 1) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, p = (1 - u ^ 2) / (1 + u ^ 2) ∧ t = 2 * u / (1 + u ^ 2) := by
  let u := t / (1 + p)
  have hd : 0 < 1 + p := by linarith
  have ht' : t ≤ 1 := by nlinarith only [hn, sq_nonneg p, sq_nonneg (t - 1)]
  refine ⟨u, ⟨div_nonneg ht hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_, ?_⟩
  · dsimp [u]; field_simp; nlinarith only [hn, congrArg (fun z : ℝ => z * p) hn]
  · dsimp [u]; field_simp; nlinarith only [hn, congrArg (fun z : ℝ => z * t) hn]

private def wallPolynomial (u v : ℝ) :=
  (v - 4 * v ^ 3 + 5 * v ^ 4) + u * (v - 10 * v ^ 2 - 4 * v ^ 3 + 5 * v ^ 4) +
    u ^ 2 * (5 + v + 10 * v ^ 2 - 4 * v ^ 3 + 10 * v ^ 4) + u ^ 3 * (-5 + v - 4 * v ^ 3)

set_option maxHeartbeats 2400000 in
-- The tensor polynomial is expanded on all sixteen squares of the subdivision.
private theorem wallPolynomial_nonneg {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    0 ≤ wallPolynomial u v := by
  obtain ⟨i, hi, x, y, hx, hy, hs, rfl⟩ := subdivision 4 (by decide) hu.1 hu.2
  obtain ⟨j, hj, z, w, hz, hw, ht, rfl⟩ := subdivision 4 (by decide) hv.1 hv.2
  unfold wallPolynomial
  norm_num only [Nat.cast_ofNat]
  field_simp
  interval_cases i <;> interval_cases j <;> norm_num1 <;> ring_nf <;> positivity

private theorem outer_scalar {p t q r : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpt : p ^ 2 + t ^ 2 = 1) (hqr : q ^ 2 + r ^ 2 = 1) :
    p * q * (2 - r - t * q - p * q) + (3 / 5) * p * r + t * (2 - p - t) ≤ 1 := by
  obtain ⟨u, hu, hpu, htu⟩ := quadrant_param hp ht hpt
  obtain ⟨v, hv, hqv, hrv⟩ := quadrant_param hq hr hqr
  have identity : 1 - (p * q * (2 - r - t * q - p * q) + (3 / 5) * p * r + t * (2 - p - t)) =
      4 * (1 - u) * wallPolynomial u v / (5 * (1 + u ^ 2) ^ 2 * (1 + v ^ 2) ^ 2) := by
    rw [hpu, htu, hqv, hrv]; unfold wallPolynomial; field_simp; ring
  have h := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (sub_nonneg.mpr hu.2)) (wallPolynomial_nonneg hu hv))
    (by positivity : 0 ≤ 5 * (1 + u ^ 2) ^ 2 * (1 + v ^ 2) ^ 2)
  linarith

private theorem middle_scalar {p t q r : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hpt : p ^ 2 + t ^ 2 = 1) (hqr : q ^ 2 + r ^ 2 = 1) :
    p * q * (2 - r - t * q - p * q) + (3 / 5) * t + p * r * (2 - q - t * r - p * r) ≤ 1 := by
  have he : p * q * (2 - r - t * q - p * q) + (3 / 5) * t + p * r * (2 - q - t * r - p * r) =
      2 * p * (q + r - q * r) - p ^ 2 - p * t + (3 / 5) * t := by
    linear_combination -(p ^ 2 + p * t) * hqr
  have hq' : q ≤ 1 := by nlinarith only [hqr, sq_nonneg r, sq_nonneg (q - 1)]
  have hr' : r ≤ 1 := by nlinarith only [hqr, sq_nonneg q, sq_nonneg (r - 1)]
  have ht' : t ≤ 1 := by nlinarith only [hpt, sq_nonneg p, sq_nonneg (t - 1)]
  have hsum : q + r - q * r ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hr')]
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hsum hp
  rcases le_total (3 / 5) p with h | h
  · nlinarith only [hm, sq_nonneg (1 - p), mul_nonneg ht (sub_nonneg.mpr h)]
  · nlinarith only [hm, sq_nonneg (p - 1 / 2), mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]

private theorem zero_middle {R : Mat} (h : IsFrame R) {j l : Axis}
    (hjl : j ≠ l) (hlm : l ≠ 2) (hmj : 2 ≠ j) (hz : R 1 j = 0) :
    |R 0 2| * margin R 0 + (3 / 10) * |R 1 2| + |R 2 2| * margin R 2 ≤ 1 / 2 := by
  obtain ⟨a, b, c, d, hp, hq⟩ := zero_form h (i := 1) (k := 0) (t := 2)
    (by decide) (by decide) (by decide) hjl hlm hmj hz
  have bound := middle_scalar (abs_nonneg _) (abs_nonneg _) hp
    (by linarith only [hq] : |R 2 j| ^ 2 + |R 0 j| ^ 2 = 1)
  unfold margin width
  rw [sum_three hjl hlm hmj, sum_three hjl hlm hmj, a, b, c, d]
  linarith only [bound]

private theorem zero_outer {R : Mat} (h : IsFrame R) {i k t j l : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i)
    (hjl : j ≠ l) (hlm : l ≠ 2) (hmj : 2 ≠ j) (hz : R i j = 0) :
    |R k 2| * margin R k + (3 / 10) * |R t 2| + |R i 2| * margin R i ≤ 1 / 2 := by
  obtain ⟨a, b, c, d, hp, hq⟩ := zero_form h hik hkt hti hjl hlm hmj hz
  have bound := outer_scalar (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp
    (by linarith only [hq] : |R t j| ^ 2 + |R k j| ^ 2 = 1)
  unfold margin width
  rw [sum_three hjl hlm hmj, sum_three hjl hlm hmj, hz, abs_zero, a, b, d]
  linarith only [bound]

private theorem rect_last (R : Mat) (hr : IsFrame R) :
    |R 0 2| * margin R 0 + (3 / 10) * |R 1 2| + |R 2 2| * margin R 2 ≤ 1 / 2 := by
  let w := ![|R 0 2|, 0, |R 2 2|]
  by_cases hz : R 0 2 = 0 ∧ R 2 2 = 0
  · simp only [hz.1, hz.2, abs_zero, zero_mul, zero_add, add_zero]
    linarith [hr.entry_le 1 2]
  obtain ⟨M, hm, he, hmin, i, hi⟩ := reduce_to_zero R hr w (b := 0) le_rfl (by
    intro M h hc hn
    suffices H : 0 < |R 0 2| * (|M 0 0| + |M 0 1|) +
        |R 2 2| * (|M 2 0| + |M 2 1|) by
      simpa [linearScore, Fin.sum_univ_three, w] using H
    rcases (not_and_or.mp hz) with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (abs_pos.mpr h)
        (add_pos (abs_pos.mpr (hn 0).1) (abs_pos.mpr (hn 0).2))) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (abs_pos.mpr h)
        (add_pos (abs_pos.mpr (hn 2).1) (abs_pos.mpr (hn 2).2))))
  have forZero {j l : Axis} (hj : j ≠ l) (hl : l ≠ 2) (hj' : 2 ≠ j) (hz : M i j = 0) :
      |M 0 2| * margin M 0 + (3 / 10) * |M 1 2| + |M 2 2| * margin M 2 ≤ 1 / 2 := by
    fin_cases i
    · linarith only [zero_outer hm (i := 0) (k := 2) (t := 1) (by decide) (by decide)
        (by decide) hj hl hj' hz]
    · exact zero_middle hm hj hl hj' hz
    · exact zero_outer hm (k := 0) (t := 1) (by decide) (by decide) (by decide) hj hl hj' hz
  have hM := hi.elim (forZero (l := 1) (by decide) (by decide) (by decide))
    (forZero (l := 0) (by decide) (by decide) (by decide))
  simp [score, linearScore, Fin.sum_univ_three, w] at hmin
  simp only [margin, width, Fin.sum_univ_three, he] at hM ⊢
  linarith only [hmin, hM]

/-- Lemma 4. Two intrinsic margins and a transverse offset of three tenths
fit inside the same tile, uniformly over its orientation. -/
theorem inside_rectangle {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hu : |u| ≤ margin R 0) (hv : |v| ≤ 3 / 10) (hw : |w| ≤ margin R 2) :
    Inside R u v w := by
  intro m
  obtain ⟨j, l, hmj, hjl, hlm⟩ := other_axes m
  have he (i) : width (columns R j l m) i = width R i := width_columns _ hjl hlm hmj _
  have h' := rect_last (columns R j l m) (hr.columns hjl hlm hmj)
  have hmarg (i) : margin (columns R j l m) i = margin R i := by simp only [margin, he]
  simp only [hmarg] at h'
  change |R 0 m| * margin R 0 + (3 / 10) * |R 1 m| + |R 2 m| * margin R 2 ≤ 1 / 2 at h'
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  simp only [abs_mul]
  linarith only [h', mul_le_mul_of_nonneg_left hu (abs_nonneg (R 0 m)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (R 1 m)),
    mul_le_mul_of_nonneg_left hw (abs_nonneg (R 2 m))]

end SquarePacking.CubePacking.Nineteen
