module

public import SquarePacking.WastedSpace.CompressionAngles.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting the long stacks strictly below the integer side -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- The half-angle tangent 2/B shortens a stack of B squares by a
strictly positive amount, while its horizontal slope is at most 5/B. -/
theorem stack_data {B : ℕ} (big : 5000000 ≤ (B : ℝ)) :
    ∃ (f : Frame) (h : ℝ), (B : ℝ) - 1 ≤ h ∧ h < B ∧
      (B - h) * B ≤ 4 ∧ f.t * B ≤ 5 ∧ h * f.D = B + f.t ∧
      f.t = 4 * B / ((B : ℝ) ^ 2 - 4) ∧ h = B - 4 * B / ((B : ℝ) ^ 2 + 4) ∧
      f.D = ((B : ℝ) ^ 2 + 4) / ((B : ℝ) ^ 2 - 4) ∧ 4 ≤ f.t * B := by
  let b : ℝ := B
  let t := 4 * b / (b ^ 2 - 4)
  let h := b - 4 * b / (b ^ 2 + 4)
  change 5000000 ≤ b at big
  have bp : 0 < b := by linarith
  have bs : 5000000 * b ≤ b ^ 2 := by nlinarith
  have den : 0 < b ^ 2 - 4 := by linarith
  have tp : 0 < t := by unfold t; positivity
  have tb : t * b ≤ 5 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ den]
    linarith
  have ts : t ≤ 1 / 1000000 := by nlinarith
  have hh : b - 1 ≤ h := by
    unfold h
    have ht : 4 * b / (b ^ 2 + 4) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have eq : h ^ 2 * (1 + t ^ 2) = (b + t) ^ 2 := by
    unfold h t
    field_simp
    ring
  obtain ⟨f, ft, height⟩ := frame_of_slope (n := B) tp ts (by linarith : 0 ≤ h) eq
  have lower : 4 ≤ t * b := by
    unfold t
    rw [div_mul_eq_mul_div, le_div_iff₀ den]
    linarith
  have hd : f.D = (b ^ 2 + 4) / (b ^ 2 - 4) := by
    apply mul_left_cancel₀ (by linarith : 0 < h).ne'
    rw [height, ft]
    change b + t = _
    unfold t h
    field_simp
    ring
  refine ⟨f, h, hh, sub_lt_self b (by positivity), ?_, ft.symm ▸ tb, height,
    ft, rfl, hd, ft.symm ▸ lower⟩
  change (b - h) * b ≤ 4
  unfold h
  rw [sub_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem short_stack {B : ℕ} (big : 5000000 ≤ (B : ℝ)) :
    ∃ (f : Frame) (h : ℝ), (B : ℝ) - 1 ≤ h ∧ h < B ∧
      (B - h) * B ≤ 4 ∧ f.t * B ≤ 5 ∧ h * f.D = B + f.t := by
  obtain ⟨f, h, lo, hi, loss, slope, height, -⟩ := stack_data big
  exact ⟨f, h, lo, hi, loss, slope, height⟩

/-- The two bands reuse the two tilts, so the square has a single
three-element set of signed angles. -/
theorem square_at_scale {k q : ℕ} (hq : 1000 ≤ (q : ℝ))
    (wide : 2 * (q : ℝ) ^ 3 ≤ k) (upper : (k : ℝ) ≤ (q : ℝ) ^ 5) :
    ∃ L β α : ℝ, 0 ≤ L ∧ L < k ∧
      Fits {0, β, α} (box L L) ((k : ℝ) ^ 2 - 146 * (q : ℝ) ^ 2) := by
  let B := q ^ 3
  let W := 4 * q ^ 2
  have cube : (B : ℝ) = (q : ℝ) ^ 3 := by simp [B]
  have width : (W : ℝ) = 4 * (q : ℝ) ^ 2 := by simp [W]
  have qs : 1000 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have big : 1000 * (q : ℝ) ^ 2 ≤ B := by
    linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (q : ℝ))]
  have kb : B ≤ k := by
    have l : (B : ℝ) ≤ k := by linarith
    exact_mod_cast l
  obtain ⟨f, h, lo, hi, loss, slope, height⟩ := short_stack (B := B) (by linarith)
  have hp : 0 ≤ h := by linarith
  have rise := (mul_le_mul_of_nonneg_left hi.le f.ht.le).trans slope
  obtain ⟨α, ends⟩ := uniform_ends f (q := q) (W := W) (by linarith) width
    (by linarith) (by linarith) rise
  let L := ((k - B : ℕ) : ℝ) + h
  have kl : ((k - B : ℕ) : ℝ) = (k : ℝ) - B := Nat.cast_sub kb
  have eq : L = (k : ℝ) - (B - h) := by unfold L; linarith
  have lp : 0 ≤ L := by unfold L; positivity
  have lt : L < (k : ℝ) := by linarith
  have wide' : f.t * h + 2 * (W + 1) ≤ ((k - B : ℕ) : ℝ) := by linarith
  have fit := f.square (A := {0, f.β, α}) (by simp) (by simp) height
    (show L = ((k - B : ℕ) : ℝ) + h from rfl) (by positivity) hp wide' ends
  have cap : (k : ℝ) ≤ B * (q : ℝ) ^ 2 := by rw [cube]; linarith
  have side : (k : ℝ) ^ 2 - L ^ 2 ≤ 8 * (q : ℝ) ^ 2 := by
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right loss (sq_nonneg (q : ℝ)),
      mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr hi.le), sq_nonneg (B - h)]
  have middle : L * f.t ≤ 5 * (q : ℝ) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right slope (sq_nonneg (q : ℝ)),
      mul_le_mul_of_nonneg_right (lt.le.trans cap) f.ht.le]
  exact ⟨L, f.β, α, lp, lt, fit.lower (by linarith only [side, middle])⟩

end SquarePacking.WastedSpace.CompressionAngles
