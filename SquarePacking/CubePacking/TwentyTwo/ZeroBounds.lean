module

public import SquarePacking.CubePacking.TwentyTwo.WallScalar

/-! # The inner-box and chord estimates at a zero entry -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

theorem zero_form {R : Mat} (h : IsFrame R) {i k t j l m : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i) (hjl : j ≠ l) (hlm : l ≠ m) (hmj : m ≠ j)
    (hz : R i j = 0) :
    |R k l| = |R i m| * |R t j| ∧ |R k m| = |R i l| * |R t j| ∧
    |R t l| = |R i m| * |R k j| ∧ |R t m| = |R i l| * |R k j| ∧
    |R i l| ^ 2 + |R i m| ^ 2 = 1 ∧ |R k j| ^ 2 + |R t j| ^ 2 = 1 := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ :
      |R k l| = _ ∧ |R k m| = _ ∧ |R t l| = _ ∧ |R t m| = _ :=
    ⟨(h.minor hti.symm hkt.symm hik.symm hmj.symm hlm.symm hjl.symm).symm,
      (h.minor hti.symm hkt.symm hik.symm hjl hlm hmj).symm,
      (h.minor hik hkt hti hmj.symm hlm.symm hjl.symm).symm,
      (h.minor hik hkt hti hjl hlm hmj).symm⟩
  have hi := h.row_sq i
  have hj := h.col_sq j
  rw [sum_three hjl hlm hmj] at hi
  rw [sum_three hik hkt hti] at hj
  simp only [hz, zero_mul, zero_sub, abs_neg, abs_mul] at e₁ e₂ e₃ e₄
  simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at hi hj
  simp only [sq_abs]
  exact ⟨e₁, e₂, e₃, e₄, hi, hj⟩

theorem zero_inner {R : Mat} (h : IsFrame R) {i k t j l m : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i) (hjl : j ≠ l) (hlm : l ≠ m) (hmj : m ≠ j)
    (hz : R i j = 0) :
    2 * ((∑ n, |R n m|) - 1) ≤ ∑ n, |R n m| * (|R n j| + |R n l|) := by
  obtain ⟨e₁, e₂, e₃, e₄, _, hv⟩ := zero_form h hik hkt hti hjl hlm hmj hz
  rw [sum_three hik hkt hti, sum_three hik hkt hti, e₁, e₂, e₃, e₄, hz, abs_zero, zero_add]
  have hp := sub_nonneg.mpr (h.entry_le i l)
  have hq := sub_nonneg.mpr (h.entry_le i m)
  have hprod := mul_nonneg (sub_nonneg.mpr (h.entry_le k j)) (sub_nonneg.mpr (h.entry_le t j))
  nlinarith only [mul_nonneg hp hq, mul_nonneg (abs_nonneg (R i l)) hprod,
    congrArg (fun z : ℝ => |R i l| * |R i m| * z) hv]

/-- The sharp length in the inner-box chord estimate. -/
def sharpLength : ℝ := 2 * (rootTwo - 1)

theorem sharp_bounds : 207 / 250 ≤ sharpLength ∧ sharpLength ≤ 83 / 100 := by
  unfold sharpLength
  constructor <;> by_contra! h
  · nlinarith only [root_sq, root_pos, h, sq_nonneg (rootTwo - 707 / 500),
      mul_self_le_mul_self root_pos.le (show rootTwo ≤ 707 / 500 by linarith)]
  · nlinarith only [root_sq, h, sq_nonneg (rootTwo - 283 / 200)]

theorem sharp_factor {t : ℝ} (ht : t ≤ rootTwo) : sharpLength * (t + 1) ≤ 2 := by
  unfold sharpLength
  nlinarith only [root_sq, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr root_bounds.1)]

private theorem sharp_pair {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : v ^ 2 + w ^ 2 = 1) :
    1 - v ≤ w * (1 - sharpLength * v) := by
  have hl : 1 ≤ v + w := by
    apply (sq_le_sq₀ zero_le_one (add_nonneg hv hw)).mp
    nlinarith only [hs, mul_nonneg hv hw]
  have hu : v + w ≤ rootTwo := by
    apply (sq_le_sq₀ (add_nonneg hv hw) root_pos.le).mp
    nlinarith only [root_sq, hs, sq_nonneg (v - w)]
  have h := mul_le_mul_of_nonneg_right (sharp_factor hu) (sub_nonneg.mpr hl)
  nlinarith only [h, congrArg (fun z : ℝ => sharpLength * z) hs]

/-- A zero in either of the rows whose margins occur in the chord estimate. -/
theorem zero_chord_side_sharp {R : Mat} (h : IsFrame R) {i k t j l m : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i) (hjl : j ≠ l) (hlm : l ≠ m) (hmj : m ≠ j)
    (hz : R i j = 0) :
    2 * (|R k m| * margin R i + |R i m| * margin R k) ≤
      |R t j| + |R t l| - 2 * sharpLength * |R t j| * |R t l| := by
  obtain ⟨e₁, e₂, e₃, e₄, _, hv⟩ := zero_form h hik hkt hti hjl hlm hmj hz
  unfold margin width
  rw [sum_three hjl hlm hmj, sum_three hjl hlm hmj, e₁, e₂, e₃, hz, abs_zero, zero_add]
  have hq := abs_nonneg (R i m)
  have hw := abs_nonneg (R t j)
  have he := sharp_pair (abs_nonneg (R k j)) hw hv
  have hpq := mul_nonneg (sub_nonneg.mpr (h.entry_le i l)) (sub_nonneg.mpr (h.entry_le i m))
  have hp := (zero_form h hik hkt hti hjl hlm hmj hz).2.2.2.2.1
  nlinarith only [mul_le_mul_of_nonneg_left he hq, mul_nonneg hw hpq,
    congrArg (fun z : ℝ => |R t j| * z) hp]

theorem zero_chord_side {R : Mat} (h : IsFrame R) {i k t j l m : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i) (hjl : j ≠ l) (hlm : l ≠ m) (hmj : m ≠ j)
    (hz : R i j = 0) :
    2 * (|R k m| * margin R i + |R i m| * margin R k) ≤
      |R t j| + |R t l| - |R t j| * |R t l| := by
  have he := zero_chord_side_sharp h hik hkt hti hjl hlm hmj hz
  nlinarith only [he, mul_le_mul_of_nonneg_right sharp_bounds.1
    (mul_nonneg (abs_nonneg (R t j)) (abs_nonneg (R t l))),
    mul_nonneg (abs_nonneg (R t j)) (abs_nonneg (R t l))]

/-- A zero in the row parallel to the chord. -/
theorem zero_chord_axis {R : Mat} (h : IsFrame R) {i k t j l m : Axis}
    (hik : i ≠ k) (hkt : k ≠ t) (hti : t ≠ i) (hjl : j ≠ l) (hlm : l ≠ m) (hmj : m ≠ j)
    (hz : R i j = 0) :
    2 * (|R t m| * margin R k + |R k m| * margin R t) ≤
      |R i j| + |R i l| - |R i j| * |R i l| := by
  obtain ⟨e₁, e₂, e₃, e₄, hp, hv⟩ := zero_form h hik hkt hti hjl hlm hmj hz
  unfold margin width
  rw [sum_three hjl hlm hmj, sum_three hjl hlm hmj, e₁, e₂, e₃, e₄, hz, abs_zero]
  have hsum : 1 ≤ |R i l| + |R i m| := by
    nlinarith only [hp, mul_nonneg (abs_nonneg (R i l)) (sub_nonneg.mpr (h.entry_le i l)),
      mul_nonneg (abs_nonneg (R i m)) (sub_nonneg.mpr (h.entry_le i m))]
  have h1 := mul_nonneg (sub_nonneg.mpr (h.entry_le k j)) (sub_nonneg.mpr (h.entry_le t j))
  have h2 := mul_nonneg (show 0 ≤ |R k j| * |R t j| by positivity) (sub_nonneg.mpr hsum)
  nlinarith only [mul_nonneg (abs_nonneg (R i l)) h1, mul_nonneg (abs_nonneg (R i l)) h2,
    congrArg (fun z : ℝ => |R i l| * z) hv]

end SquarePacking.CubePacking.TwentyTwo
