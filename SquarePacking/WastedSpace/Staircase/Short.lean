module

public import SquarePacking.WastedSpace.Staircase.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two orientations below an integer

For side k-r take n = ceil(u) and height n-r. A stack of n squares then
has exactly this height for some slope at most 16u/k, provided k ≤ u²
and k²r ≤ u³. The cost of the two bands is O(u).
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

/-- A shorter stack needs a different root from the one used for arbitrary
fractional parts. At the left endpoint its height is strictly too large. -/
theorem short_frame {n : ℕ} {h r b : ℝ} (eq : (n : ℝ) = h + r)
    (hh : 1 ≤ h) (hr : 0 < r) (room : r + b ≤ h) (hb : 0 < b) (small : b ≤ 1 / 1000000)
    (right : 3 * (r + b) ≤ h * b ^ 2) :
    ∃ f : Frame, f.t ≤ b ∧ h * f.D = n + f.t := by
  let F (t : ℝ) := h ^ 2 * (1 + t ^ 2) - (n + t) ^ 2
  have lo : F 0 < 0 := by unfold F; rw [eq]; nlinarith
  have hi : 0 ≤ F b := by
    have a : 2 * h + r + b ≤ 3 * h := by linarith
    unfold F; rw [eq]
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ r+b by positivity),
      mul_le_mul_of_nonneg_left right (zero_le_one.trans hh)]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.le
    (show ContinuousOn F (Icc 0 b) by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Icc (F 0) (F b) from ⟨lo.le,hi⟩)
  have tp : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact lo.ne he)
  obtain ⟨f,ft,height⟩ := frame_of_slope tp (ht.2.trans small)
    (zero_le_one.trans hh) (sub_eq_zero.mp he)
  exact ⟨f, ft.le.trans ht.2, height⟩

/-- The construction uses the grid and a single additional signed orientation. -/
theorem two_short {k : ℕ} {r u : ℝ} (hr : 0 < r) (half : r ≤ 1 / 2)
    (hu : 2 ≤ u) (wide : 16000000 * u ≤ k)
    (sq : (k : ℝ) ≤ u ^ 2) (cube : (k : ℝ) ^ 2 * r ≤ u ^ 3) :
    ∃ β : ℝ, Fits {0, β} (box (k-r) (k-r)) (((k : ℝ)-r) ^ 2 - 60 * u) := by
  have up : 0 < u := by linarith
  have kp : 0 < (k : ℝ) := by linarith
  let n := ⌈u⌉₊
  let h := (n : ℝ) - r
  let b := 16 * u / k
  have nl : u ≤ n := Nat.le_ceil _
  have nh : (n : ℝ) < u + 1 := Nat.ceil_lt_add_one up.le
  have hlo : u ≤ 2 * h := by unfold h; linarith
  have hh : 1 ≤ h := by linarith
  have hhi : h ≤ 2 * u := by unfold h; linarith
  have small : b ≤ 1 / 1000000 := (div_le_iff₀ kp).mpr (by linarith)
  have bk : b * k = 16 * u := div_mul_cancel₀ _ kp.ne'
  have right : 3 * (r + b) ≤ h * b ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos kp 2)
    rw [mul_assoc h, ← mul_pow, bk]
    linarith only [cube,mul_le_mul_of_nonneg_left sq up.le,
      mul_le_mul_of_nonneg_right hlo (sq_nonneg u),
      congrArg (fun x : ℝ => x * k) bk, show 0 < u ^ 3 by positivity]
  obtain ⟨f,ft,height⟩ := short_frame (n := n) (by unfold h; ring) hh hr (by linarith)
    (by unfold b; positivity) small right
  have nk : n ≤ k := by exact_mod_cast (show (n : ℝ) ≤ k by linarith)
  have split : (k : ℝ) - r = ((k - n : ℕ) : ℝ) + h := by
    rw [Nat.cast_sub nk]; unfold h; ring
  have fit : f.t * h ≤ ((k - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub nk]
    linarith [mul_le_mul_of_nonneg_right f.small (zero_le_one.trans hh)]
  refine ⟨f.β, (f.two_fits height split (zero_le_one.trans hh) fit).lower ?_⟩
  linarith only [mul_le_mul_of_nonneg_right ft kp.le, mul_pos hr f.ht, hhi, bk, hu]


end SquarePacking.WastedSpace.Staircase
