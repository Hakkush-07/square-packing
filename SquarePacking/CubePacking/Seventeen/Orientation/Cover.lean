module

public import SquarePacking.CubePacking.Seventeen.Orientation.Face

/-! # Removing the last orientation condition from the light-mark lemma -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

namespace Orientation

/-- The negative alternative in the opposite-sign case would already
contradict the shifted chord bound. -/
private theorem branch_bound {x y t v m : ℝ} (ht : 1 / 5 ≤ t) (hv : 0 ≤ v)
    (h : m < |y * (t - 1 / 10) + x * v|) (hm : |y| * (t - 1 / 10) ≤ m) :
    m < |x| * v + (if agree x y then |y| * (t - 1 / 10) else -(|y| / 10)) := by
  have hu : 0 ≤ t - 1 / 10 := by linarith
  split
  · have g := h.trans_le (abs_add_le ..)
    rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hu] at g
    linarith
  · rename_i hn
    have he : x * y < 0 := lt_of_not_ge (fun hx => hn (decide_eq_true hx))
    have hy := mul_le_mul_of_nonneg_right (show 1 / 10 ≤ t - 1 / 10 by linarith) (abs_nonneg y)
    rcases mul_neg_iff.mp he with ⟨hx, he⟩ | ⟨hx, he⟩
    · simp only [abs_of_pos hx, abs_of_neg he] at hm hy ⊢
      rcases lt_abs.mp h with h | h
      · linarith
      · linarith only [h, hm, mul_nonneg hx.le hv]
    · simp only [abs_of_neg hx, abs_of_pos he] at hm hy ⊢
      rcases lt_abs.mp h with h | h
      · linarith only [h, hm, mul_nonpos_of_nonpos_of_nonneg hx.le hv]
      · linarith

private theorem selected {R : Mat} {j k l : Axis} {x y z : ℝ}
    (o : Ordered R x y z) (hx : 7 / 10 ≤ x) (hy : 37 / 100 ≤ y)
    (hy' : y ≤ 3 / 5) (hz : z ≤ 13 / 100) (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (miss : (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k| <
      |R 1 l * (x - 3 / 5) - R 0 l * (y - 3 / 5)|) : Inside R (x - 1 / 2) y z := by
  let w := |R 0 j| + |R 0 k|
  let t := x - 1 / 2
  have hr := o.frame
  have hw : 0 ≤ w := by unfold w; positivity
  have ht : 1 / 5 ≤ t := by unfold t; linarith
  have hb := hr.row_sq 0
  have hc := hr.col_sq l
  have hd := hr.row_sq 2
  rw [sum_three hjk hkl hlj] at hb hd
  rw [Fin.sum_univ_three] at hc
  have hwidth : 1 ≤ |R 0 l| ^ 2 + w ^ 2 := by
    unfold w
    nlinarith only [hb, sq_abs (R 0 l), sq_abs (R 0 j), sq_abs (R 0 k),
      mul_nonneg (abs_nonneg (R 0 j)) (abs_nonneg (R 0 k))]
  have wall : t ≤ 1 - (|R 0 l| + w) / 2 := by
    have he := o.wallX
    unfold margin width at he
    rw [sum_three hjk hkl hlj] at he
    unfold t w
    linarith only [he]
  have base : |R 1 l| * (t - 1 / 10) ≤ (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k| := by
    have hu : t - 1 / 10 ≤ margin R 0 - 1 / 10 := by unfold t; linarith only [o.wallX]
    linarith only [shifted_bound hr hjk hkl hlj, mul_le_mul_of_nonneg_left hu (abs_nonneg (R 1 l)),
      mul_nonneg (abs_nonneg (R 0 l)) (sub_nonneg.mpr (margin_tenth hr 1))]
  rw [show R 1 l * (x - 3 / 5) - R 0 l * (y - 3 / 5) =
      R 1 l * (t - 1 / 10) + R 0 l * (3 / 5 - y) by unfold t; ring] at miss
  apply of_safe hr hw hwidth wall (by linarith) (by linarith) o.pos hz
  exact from_column (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hw (abs_nonneg _) (abs_nonneg _)
    (by simpa only [sq_abs] using hc) (by simpa only [sq_abs] using hd) hwidth
    (width_constraint hr hjk hkl hlj) ht wall hy hy'
    (branch_bound ht (sub_nonneg.mpr hy') miss base)

end Orientation

/-- Section 4 of the nineteen-cube note. If neither shifted point is inside
the tile, the two violated projections force the face centre to be inside. -/
theorem orientation_test : OrientationTest := by
  intro R x y z o hx hy hy' hz
  apply or_iff_not_imp_right.mpr
  intro hn
  have hr := o.frame
  have hx' : x ≤ 1 := by
    have he := o.wallX
    unfold margin width at he
    rw [Fin.sum_univ_three] at he
    have hs := hr.row_sq 0
    rw [Fin.sum_univ_three] at hs
    have hw : 1 ≤ |R 0 0| + |R 0 1| + |R 0 2| := by
      apply (sq_le_sq₀ zero_le_one (by positivity)).mp
      nlinarith only [hs, sq_abs (R 0 0), sq_abs (R 0 1), sq_abs (R 0 2),
        mul_nonneg (abs_nonneg (R 0 0)) (abs_nonneg (R 0 1)),
        mul_nonneg (abs_nonneg (R 0 1)) (abs_nonneg (R 0 2)),
        mul_nonneg (abs_nonneg (R 0 0)) (abs_nonneg (R 0 2))]
    linarith only [hw, he]
  let u := x - 3 / 5
  let v := y - 3 / 5
  let t := z + 1 / 2
  have ht : 0 ≤ t := by unfold t; linarith [o.pos]
  have ht' : t ≤ 1 := by unfold t; linarith
  have h₀ : Inside R u v 0 := by
    apply inside_ball hr
    unfold u v
    linarith only [sq_within (x := x - 3 / 5) (r := 2 / 5) (by linarith) (by linarith),
      sq_within (x := y - 3 / 5) (r := 23 / 100) (by linarith) (by linarith)]
  have h₁ : ¬Inside R u v t := fun h => hn (.inr h)
  have h₂ : ¬Inside R u v (t - 1) := by
    rw [show t - 1 = z - 1 / 2 by unfold t; ring]
    exact fun h => hn (.inl h)
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R u v t j| := by simpa [Inside, slab] using h₁
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R u v (t - 1) k| := by simpa [Inside, slab] using h₂
  have hjk : j ≠ k := by
    rintro rfl
    apply distinct_of_between hj hk (slab_gap hr j (by ring_nf; norm_num)) (h₀ j)
      (sub_nonneg.mpr ht') ht (by linarith)
    unfold slab
    ring
  obtain ⟨l, hkl, hlj⟩ : ∃ l : Axis, k ≠ l ∧ l ≠ j := by
    revert hjk
    fin_cases j <;> fin_cases k <;> decide
  have h := two_misses_signed hr hjk hkl hlj ht ht' h₀ hj hk
  rw [one_mul] at h
  exact Orientation.selected o hx hy hy' hz hjk hkl hlj h

theorem Ordered.light_hit {R : Mat} {x y z : ℝ} (o : Ordered R x y z) : LightHit R x y z := by
  rcases le_total x (1 / 2) with hx | hx
  · exact o.inner_light hx
  rcases le_total z (1 / 2) with hz | hz
  · exact o.outer_light orientation_test hx hz
  · exact .inr (o.high hz)

end SquarePacking.CubePacking.Seventeen
