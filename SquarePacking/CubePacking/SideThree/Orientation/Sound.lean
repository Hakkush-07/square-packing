module

public import SquarePacking.CubePacking.SideThree.Orientation.Bounds
public import SquarePacking.CubePacking.SideThree.Orientation.Certificate

/-! # A failed chord test forces the face inequalities -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Orientation

variable {q : Box} {a b c s h w t y : ℝ} {same : Bool}

namespace Box.Bounds
variable (e : Bounds q a b c s h) (f : Failure a b c s h w t y same)
include e f

theorem gap : (q.need same : ℝ) < q.aU * (3 / 5 - y) := by
  have hu := mul_le_mul_of_nonneg_right e.au (sub_nonneg.mpr f.hy')
  have ht := e.threshold_le f
  have hm := f.miss
  unfold need
  cases same
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sub, Rat.cast_neg, Rat.cast_div,
      Rat.cast_ofNat] at hm ⊢
    linarith only [hm, ht, e.bl, hu]
  · have hl : 0 ≤ t - 1 / 10 := by linarith only [f.ht]
    have ht' : t - 1 / 10 ≤ (q.limit : ℝ) - 1 / 10 := by linarith only [e.time f]
    have hg := mul_le_mul e.bu ht' hl (f.hb.trans e.bu)
    simp only [↓reduceIte, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] at hm ⊢
    linarith only [hm, ht, hu, hg]

theorem cap_gt : y < (q.cap same : ℝ) := by
  unfold cap
  push_cast
  exact lt_sub_comm.mp ((div_lt_iff₀ e.a₁).mpr (by linarith only [e.gap f]))

theorem sufficient (check : q.branch same = true) : Safe (a * s) (b * s) c t y same := by
  rcases Bool.or_eq_true_iff.mp check with h | h
  · have hc : 23 / 100 * (q.aU : ℝ) ≤ q.need same := by
      have hr := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
      push_cast at hr
      exact hr
    have hy : 3 / 5 - y ≤ 23 / 100 := by linarith only [f.hy]
    linarith only [hc, e.gap f, mul_le_mul_of_nonneg_left hy e.a₁.le]
  obtain ⟨hface, hrest⟩ := Bool.and_eq_true_iff.mp h
  have ht : 0 ≤ t := by linarith only [f.ht]
  have hy : 0 ≤ y := by linarith only [f.hy]
  have tx := e.time f
  have yc := (e.cap_gt f).le
  have hx := e.low.1.trans e.x.1
  have hb := e.low.2.trans e.ybounds.1
  have hxu := hx.trans e.x.2
  have hyu := hb.trans e.ybounds.2
  have d := mul_le_mul e.x.2 tx ht hxu
  have g := mul_le_mul e.ybounds.2 yc hy hyu
  constructor
  · rcases of_decide_eq_true hface with h | ⟨hi, hj⟩
    · have h' : (q.xU : ℝ) * q.limit + q.yU * q.cap same + 13 / 100 * q.cU ≤ 1 / 2 :=
        by
          have hr := (Rat.cast_le (K := ℝ)).mpr h
          push_cast at hr
          exact hr
      left
      linarith only [h', d, g, e.cu]
    · right
      have hi' := (Rat.cast_le (K := ℝ)).mpr hi
      have hj' := (Rat.cast_le (K := ℝ)).mpr hj
      push_cast at hi' hj'
      exact ⟨hi'.trans e.x.1, yc.trans hj'⟩
  · have h' : (q.remainder same (q.cap same) : ℝ) ≤ 1 / 4 := by
      have hr := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hrest)
      push_cast at hr
      exact hr
    have hX : (a * s) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith only [f.unit, f.cs, mul_nonneg (sq_nonneg a) (sq_nonneg c),
        sq_nonneg b, congrArg (fun z : ℝ => a ^ 2 * z) f.cs]
    have hY : (b * s) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith only [f.unit, f.cs, mul_nonneg (sq_nonneg b) (sq_nonneg c),
        sq_nonneg a, congrArg (fun z : ℝ => b ^ 2 * z) f.cs]
    have mono {u v r R : ℝ} (h₁ : 0 ≤ u) (h₂ : u ≤ v) (h₃ : v ^ 2 ≤ 1)
        (hr : 0 ≤ r) (hrR : r ≤ R) :
        (1 - v ^ 2) * r ^ 2 ≤ (1 - u ^ 2) * R ^ 2 :=
      have hm := sub_le_sub_left (pow_le_pow_left₀ h₁ h₂ 2) (1 : ℝ)
      mul_le_mul hm (pow_le_pow_left₀ hr hrR 2) (sq_nonneg _) ((sub_nonneg.mpr h₃).trans hm)
    have h₁ := mono e.low.1 e.x.1 hX ht tx
    have h₂ := mono e.low.2 e.ybounds.1 hY hy yc
    have h₃ := mul_le_mul e.cu (add_le_add d g)
      (add_nonneg (mul_nonneg hx ht) (mul_nonneg hb hy)) (f.hc.trans e.cu)
    unfold remainder at h'
    cases same
    · have h₄ := mul_le_mul d g (mul_nonneg hb hy) (mul_nonneg hxu (ht.trans tx))
      simp only [Bool.false_eq_true, ↓reduceIte] at h' ⊢
      push_cast at h'
      linarith only [h₁, h₂, h₃, h₄, h']
    · have h₄ := mul_le_mul (mul_le_mul e.x.1 f.ht (by norm_num) hx)
        (mul_le_mul e.ybounds.1 f.hy (by norm_num) hb)
        (mul_nonneg e.low.2 (by norm_num)) (mul_nonneg hx ht)
      simp only [↓reduceIte] at h' ⊢
      push_cast at h'
      linarith only [h₁, h₂, h₃, h₄, h']

end Box.Bounds

theorem Covered.safe (hcov : Covered q) (f : Failure a b c s h w t y same)
    (hq : q.contains b c h) : Safe (a * s) (b * s) c t y same := by
  induction hcov with
  | leaf q h =>
    obtain ⟨v, h⟩ := Bool.and_eq_true_iff.mp h
    have e := Box.bounds f hq v
    rcases Bool.or_eq_true_iff.mp h with ht | ht
    · have hu : (q.limit : ℝ) < 1 / 5 := by
        have hr := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true ht)
        push_cast at hr
        exact hr
      exact (hu.not_ge (f.ht.trans (e.time f))).elim
    apply e.sufficient f
    cases same
    · exact (Bool.and_eq_true_iff.mp ht).2
    · exact (Bool.and_eq_true_iff.mp ht).1
  | split q i _ _ l r => exact (Box.split hq i).elim l r

theorem Failure.safe [Orientation.Cover]
    (f : Failure a b c s h w t y same) : Safe (a * s) (b * s) c t y same := by
  apply Cover.covered.safe f
  have hb : b ≤ 1 := by nlinarith only [f.unit, sq_nonneg a, sq_nonneg (b - 1)]
  have hc : c ≤ 1 := by nlinarith only [f.cs, sq_nonneg s, sq_nonneg (c - 1)]
  norm_num [Box.contains, root, Box.bL, Box.bU, Box.cL, Box.cU, Box.hL, Box.hU, Box.frac, scale]
  exact ⟨f.hb, hb, f.hc, hc, f.hh, f.hi⟩

end SquarePacking.CubePacking.Seventeen.Orientation
