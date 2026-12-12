module

public import SquarePacking.CubePacking.SideThree.Segment

/-! # A tile in the central region missing all edge midpoints

Four missed points would require four different intrinsic coordinates of the
tile. The two opposite pairs have captured midpoints. On the mixed segments
the central argument uses the fraction 3/8 and the face test uses 1/2.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

private theorem missed {R : Mat} {u v w : ℝ} (h : ¬Inside R u v w) :
    ∃ j, 1 / 2 < |slab R u v w j| := by simpa [Inside, slab] using h

private theorem offset_sq {p t u : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hu : |u| ≤ 1 / 2) :
    (p - t * u) ^ 2 ≤ (p + t / 2) ^ 2 := by
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 ht
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 ht
  apply sq_within <;> linarith only [lo, hi, hp]

private theorem mixed {R : Mat} (hr : IsFrame R) {x p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : (x - t / 2) ^ 2 + (p + (1 - t) / 2) ^ 2 + (q + t / 2) ^ 2 ≤ 1 / 4)
    {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) {j k : Axis}
    (hj : 1 / 2 < |slab R x (p - u) q j|) (hk : 1 / 2 < |slab R (x - 1 / 2) p (q - v) k|) :
    j ≠ k := by
  rintro rfl
  have ha := abs_le.mp hu
  have hb := abs_le.mp hv
  have hd : |slab R x (p - u) q j - slab R (x - 1 / 2) p (q - v) j| ≤ 1 := by
    have h := inside_ball hr (u := 1 / 4) (v := -u / 2) (w := v / 2)
      (by linarith only [sq_within (x := -u / 2) (r := 1 / 4) (by linarith) (by linarith),
        sq_within (x := v / 2) (r := 1 / 4) (by linarith) (by linarith)]) j
    unfold slab
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hc := inside_ball hr (u := x - t / 2) (v := p - (1 - t) * u) (w := q - t * v)
    ((add_le_add (add_le_add le_rfl (offset_sq hp (sub_nonneg.mpr ht.2) hu))
      (offset_sq hq ht.1 hv)).trans hs) j
  apply distinct_of_between hj hk hd hc (sub_nonneg.mpr ht.2) ht.1 (by linarith)
  unfold slab
  ring

/-- When both midpoints are inside, a common fraction `t` reaching the
inscribed ball on all four mixed segments rules out four missed endpoints. -/
theorem four_misses_impossible {R : Mat} (hr : IsFrame R) {x p q t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : (x - t / 2) ^ 2 + (p + (1 - t) / 2) ^ 2 + (q + t / 2) ^ 2 ≤ 1 / 4)
    (h₀ : Inside R x p q) (h₁ : Inside R (x - 1 / 2) p q)
    (yp : ¬Inside R x (p - 1 / 2) q) (ym : ¬Inside R x (p + 1 / 2) q)
    (zp : ¬Inside R (x - 1 / 2) p (q - 1 / 2)) (zm : ¬Inside R (x - 1 / 2) p (q + 1 / 2)) :
    False := by
  obtain ⟨i, hi⟩ := missed yp
  obtain ⟨j, hj⟩ := missed ym
  obtain ⟨k, hk⟩ := missed zp
  obtain ⟨l, hl⟩ := missed zm
  have hij : i ≠ j := by
    rintro rfl
    apply distinct_of_between hi hj (slab_gap hr i (by ring_nf; norm_num)) (h₀ i)
      zero_le_one zero_le_one (by norm_num)
    unfold slab
    ring
  have hkl : k ≠ l := by
    rintro rfl
    apply distinct_of_between hk hl (slab_gap hr k (by ring_nf; norm_num)) (h₁ k)
      zero_le_one zero_le_one (by norm_num)
    unfold slab
    ring
  rw [← sub_neg_eq_add] at hj hl
  have four : ∀ i j k l : Axis, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → False :=
    by decide +kernel
  apply four i j k l hij hkl
  · exact mixed hr hp hq ht hs (by norm_num) (by norm_num) hi hk
  · exact mixed hr hp hq ht hs (by norm_num) (by norm_num) hi hl
  · exact mixed hr hp hq ht hs (by norm_num) (by norm_num) hj hk
  · exact mixed hr hp hq ht hs (by norm_num) (by norm_num) hj hl

private theorem central_face {R : Mat} (hr : IsFrame R) {x p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpx : p ≤ x) (hqx : q ≤ x)
    (hxp : x + p ≤ 1 / 2) (hxq : x + q ≤ 1 / 2)
    (h₀ : Inside R x p q) (h₁ : Inside R (x - 1 / 2) p q) (m : MissEdges R x p q) :
    Inside R x (p - 1 / 2) q ∨ Inside R x (p + 1 / 2) q := by
  by_contra! miss
  have hs := segment_bound hp hq hpx hqx hxp hxq
    (le_of_not_gt fun h => miss.1 (inside_ball hr (by linarith)))
    (le_of_not_gt fun h => m.yp (inside_ball hr (by linarith)))
    (le_of_not_gt fun h => m.zp (inside_ball hr (by linarith)))
  exact four_misses_impossible hr hp hq (x := x) (t := 3 / 8) ⟨by norm_num, by norm_num⟩
    (by linarith only [hs]) h₀ h₁ miss.1 miss.2 m.zp m.zm

theorem Ordered.central {R : Mat} {x y z : ℝ} (o : Ordered R x y z)
    (hx : x ≤ 1 / 2) (m : MissEdges R x y z) :
    Inside R x y z ∧ Inside R (x - 1 / 2) y z ∧
    (Inside R x (y - 1 / 2) z ∨ Inside R x (y + 1 / 2) z) ∧
    (Inside R x y (z - 1 / 2) ∨ Inside R x y (z + 1 / 2)) := by
  have hz := o.pos
  have hy := hz.trans o.zy
  have ha := hy.trans o.yx
  have hzz := pow_le_pow_left₀ hz o.zy 2
  have hs : x + y ≤ 1 / 2 := by
    by_contra! h
    apply m.yp
    apply inside_ball o.frame
    have hh := mul_le_mul (show 1 / 2 - x ≤ y by linarith)
      (sub_le_sub_left o.yx (1 / 2)) (sub_nonneg.mpr hx) hy
    nlinarith only [hh, hzz, mul_nonneg hy (sub_nonneg.mpr (o.yx.trans hx))]
  have ht : x + z ≤ 1 / 2 := by linarith only [hs, o.zy]
  have h₀ : Inside R x y z := by
    apply inside_ball o.frame
    nlinarith only [hzz, mul_le_mul_of_nonneg_right o.yx hy, mul_nonneg ha hy,
      pow_le_pow_left₀ (add_nonneg ha hy) hs 2]
  have h₁ : Inside R (x - 1 / 2) y z := by
    apply inside_ball o.frame
    nlinarith only [hzz, mul_le_mul_of_nonneg_right o.yx hy,
      mul_le_mul_of_nonneg_left hs ha, sq_nonneg x]
  refine ⟨h₀, h₁, central_face o.frame hy hz o.yx (o.zy.trans o.yx) hs ht h₀ h₁ m, ?_⟩
  let p : Equiv.Perm Axis := Equiv.swap 1 2
  let e := Equiv.refl Axis
  have swap (a b c : ℝ) : Inside (R.submatrix p e) a b c ↔ Inside R a c b := by
    simp only [Inside, Matrix.submatrix_apply, p, e, Equiv.refl_apply]
    simp [Equiv.swap_apply_def, add_right_comm]
  have h := central_face (o.frame.reindex p e) hz hy (o.zy.trans o.yx) o.yx ht hs
    ((swap ..).mpr h₀) ((swap ..).mpr h₁)
    ⟨(swap ..).not.mpr m.zp, (swap ..).not.mpr m.zm, (swap ..).not.mpr m.yp, (swap ..).not.mpr m.ym⟩
  simpa only [swap] using h

end SquarePacking.CubePacking.Seventeen
