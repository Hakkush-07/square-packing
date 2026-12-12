module

public import SquarePacking.CubePacking.Geometry.Sections

/-! # The unit chord used in the 42-mark argument

At distance at most (√2 − 1)/2 from the centre, every vertical line
meets the tile in a segment of length at least one spanning centre height.
The proof works in any orthogonal frame.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

private theorem chord_scalar {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h1 : s ≤ 1) (he : s ^ 2 = x ^ 2 + y ^ 2) :
    (rootTwo - 1) / 2 * s ≤ (x + y) / 2 - x * y := by
  have hlow : s ≤ x + y := by
    apply (sq_le_sq₀ hs (add_nonneg hx hy)).mp
    nlinarith only [he, mul_nonneg hx hy]
  have hhigh : x + y ≤ rootTwo * s := by
    apply (sq_le_sq₀ (add_nonneg hx hy) (mul_nonneg root_pos.le hs)).mp
    rw [mul_pow, root_sq]
    nlinarith only [he, sq_nonneg (x - y)]
  have hsum : x + y + s ≤ rootTwo + 1 := by
    linarith only [hhigh, mul_le_mul_of_nonneg_left h1 root_pos.le, h1]
  have hp := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hlow)
  nlinarith only [hp, he, mul_le_mul_of_nonneg_left hhigh root_pos.le,
    congrArg (fun a : ℝ => a * s) root_sq]

private theorem chord_normal {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) {u v : ℝ}
    (hd : u ^ 2 + v ^ 2 ≤ ((rootTwo - 1) / 2) ^ 2) :
    |R 1 l| * |u| + |R 0 l| * |v| ≤ (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k| := by
  let s := Real.sqrt (R 2 j ^ 2 + R 2 k ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s ^ 2 = R 2 j ^ 2 + R 2 k ^ 2 := Real.sq_sqrt (by positivity)
  have hrow := hr.row_sq 2
  have hcol := hr.col_sq l
  rw [sum_three hjk hkl hlj] at hrow
  rw [Fin.sum_univ_three] at hcol
  have h1 : s ≤ 1 := by nlinarith only [he, hrow, sq_nonneg (R 2 l), sq_nonneg (s - 1)]
  have ha : |R 1 l| ^ 2 + |R 0 l| ^ 2 = s ^ 2 := by
    rw [sq_abs, sq_abs]
    linarith
  refine le_trans ?_ (chord_scalar (abs_nonneg _) (abs_nonneg _) hs h1
    (by rw [sq_abs, sq_abs]; exact he))
  have hpos : 0 ≤ (rootTwo - 1) / 2 := by linarith only [root_bounds.1]
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hpos hs)).mp
  have hadd := mul_le_mul_of_nonneg_right hd (sq_nonneg s)
  have heq : (|R 1 l| * |u| + |R 0 l| * |v|) ^ 2 + (|R 1 l| * |v| - |R 0 l| * |u|) ^ 2 =
      (|u| ^ 2 + |v| ^ 2) * (|R 1 l| ^ 2 + |R 0 l| ^ 2) := by ring
  rw [ha, sq_abs, sq_abs] at heq
  rw [mul_pow]
  linarith only [hadd, heq, sq_nonneg (|R 1 l| * |v| - |R 0 l| * |u|)]

/-- A common test for two points one unit apart, straddling centre height. -/
theorem chord_hits_of_bound {R : Mat} (hr : IsFrame R) {u v t : ℝ}
    (hc : Inside R u v 0)
    (bound : ∀ {j k l : Axis}, j ≠ k → k ≠ l → l ≠ j →
      |R 1 l| * |u| + |R 0 l| * |v| ≤ (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k|)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Inside R u v t ∨ Inside R u v (t - 1) := by
  by_contra! h
  obtain ⟨j, k, l, hjk, hkl, hlj, _, _, hj, hk⟩ :=
    missed_chord_axes hr ht ht' le_rfl hc h.1 h.2
  have hm := two_misses hr hjk hkl hlj ht ht' hc hj hk
  rw [one_mul] at hm
  exact hm.not_ge (bound hjk hkl hlj)

/-- Of two points one unit apart straddling centre height, one lies in the tile. -/
theorem unit_chord_hits {R : Mat} (hr : IsFrame R) {u v t : ℝ}
    (hd : u ^ 2 + v ^ 2 ≤ ((rootTwo - 1) / 2) ^ 2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Inside R u v t ∨ Inside R u v (t - 1) := by
  have hc : Inside R u v 0 := inside_ball hr (by
    nlinarith only [hd, root_sq, root_bounds.1])
  exact chord_hits_of_bound hr hc (fun hjk hkl hlj => chord_normal hr hjk hkl hlj hd) ht ht'

/-- Intersect the two closed sets of allowable endpoints. -/
theorem chord_of_hits {R : Mat} {u v : ℝ} (h0 : Inside R u v 0)
    (hits : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Inside R u v t ∨ Inside R u v (t - 1)) :
    ∃ a : ℝ, 0 ∈ Set.Icc a (a + 1) ∧ ∀ z ∈ Set.Icc a (a + 1), Inside R u v z := by
  exact chord_interval_of_hits zero_le_one h0 hits

/-- The segment can be chosen to contain the point at centre height. -/
theorem unit_chord {R : Mat} (hr : IsFrame R) {u v : ℝ}
    (hd : u ^ 2 + v ^ 2 ≤ ((rootTwo - 1) / 2) ^ 2) :
    ∃ a : ℝ, 0 ∈ Set.Icc a (a + 1) ∧ ∀ z ∈ Set.Icc a (a + 1), Inside R u v z := by
  exact chord_of_hits (inside_ball hr (by nlinarith only [hd, root_sq, root_bounds.1]))
    (fun _ => unit_chord_hits hr hd)

/-- Exact rational version for the tests in the incidence proof. -/
theorem chord_hits_207 {R : Mat} (hr : IsFrame R) {u v t : ℝ}
    (hd : u ^ 2 + v ^ 2 ≤ (207 / 1000 : ℝ) ^ 2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Inside R u v t ∨ Inside R u v (t - 1) := by
  have hb : 207 / 1000 ≤ (rootTwo - 1) / 2 := by nlinarith only [root_sq, root_pos]
  exact unit_chord_hits hr (hd.trans (pow_le_pow_left₀ (by norm_num) hb 2)) ht ht'

end SquarePacking.CubePacking.Seventeen
