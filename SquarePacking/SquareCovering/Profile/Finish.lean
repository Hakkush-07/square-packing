module

public import SquarePacking.SquareCovering.Profile.Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The first and last pieces of an end -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

variable {a : Timing} {d : ℝ}

theorem finish (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1) : Finish a d 5000000 := by
  have dp : 0 < d := by linarith
  have ht := a.pos
  have hz := a.zp
  have dd : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  have one : 1 ≤ d ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨by linarith,scale,by norm_num,?_,?_⟩
  · intro b T p hb lo hi big
    have c := separated hd scale hb lo (by linarith only [hi,ht]) (room scale (by
      linarith only [big] : 1 ≤ a.t ^ 2 * (T - p * b)))
    exact c.mono (by linarith only [sq_nonneg d,show 0 ≤ a.t * d * b by positivity])
      (fun _ _ e => e)
  intro N W T q ω A low up near wmax high bound lo inc hi ha an
  have qp := ht.trans_le lo
  obtain ⟨U,hu,ll,lr⟩ := split_width hd scale low
  have un : (U : ℝ) ≤ N := by linarith only [ll,one]
  have cost : (q + ω) * U ≤ 36 * d ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg U), span scale up,
      mul_le_mul_of_nonneg_left un ht.le]
  have spare : 1 ≤ a.t ^ 2 * (T - (q + ω) * U) := by
    linarith only [high, mul_le_mul_of_nonneg_left cost (sq_nonneg a.t),
      congrArg (a.t * ·) scale,a.small]
  obtain ⟨b,bu,ba,r,h⟩ := bent hd scale hu lo inc hi ha spare
  let F := q * U + ω * b
  have fp : 0 ≤ F := by unfold F; positivity
  have f : F ≤ (q + ω) * U := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left bu inc]
  have diff : 0 < T - F := by
    have s : 0 < T - (q + ω) * U :=
      pos_of_mul_pos_right (zero_lt_one.trans_le spare) (sq_nonneg _)
    linarith only [s,f]
  have wide : 500 * d ^ 2 ≤ W - U + a.z * F := by
    linarith only [near,ll,one,mul_nonneg hz.le fp]
  have wm : W - U + a.z * F ≤ 1500 * d ^ 2 := by
    linarith only [wmax,lr,one,mul_le_mul_of_nonneg_right a.upper fp,
      mul_le_mul_of_nonneg_left (show F ≤ T by linarith only [diff]) (sq_nonneg a.t),bound]
  have n := narrow hd scale wide wm diff (by
    linarith only [bound,mul_nonneg (sq_nonneg a.t) fp])
  refine (h.union (n.move U F)).mono ?_ ?_
  · have err := tip_error an scale lo inc hi (Nat.cast_nonneg U) un up near lr
      (Nat.cast_nonneg b) bu ba r
    have le : a.t * d * U ≤ 12 * d ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right (span scale up) dp.le,
        mul_le_mul_of_nonneg_left un (mul_pos ht dp).le]
    change _ ≤ (W - U) * F + _ at err
    linarith only [err,le,dd,one,mul_nonneg hz.le (sq_nonneg F)]
  rintro x y ⟨x0,x1,y1,y0⟩
  rcases le_total x (U : ℝ) with l | l
  · exact Or.inl ⟨x0,l,y0,y1⟩
  · have bot : F ≤ y := (add_le_add (mul_le_mul_of_nonneg_left l qp.le)
      (mul_le_mul_of_nonneg_left (le_min (bu.trans l) ba) inc)).trans y0
    exact Or.inr ⟨sub_nonneg.mpr l, by linarith only [x1], sub_nonneg.mpr bot,
      by linarith only [y1]⟩

def initial (W S z q : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ W + z * y ∧ -S ≤ y ∧ y ≤ q * x

theorem start_interval (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    {N : ℕ} {W S : ℝ} (low : 1 / 4 ≤ a.t ^ 2 * N) (up : a.t ^ 2 * N ≤ 12)
    (near : N - 4 ≤ W) (wn : W ≤ N) (se : 10 ≤ a.t ^ 2 * S) (su : a.t ^ 2 * S ≤ 12) :
    Build univ (W * S - a.z * S ^ 2 / 2 + a.t * (N : ℝ) ^ 2 / 2 + 5000000 * d ^ 3)
      (initial W S a.z a.t) := by
  have dp : 0 < d := by linarith
  have ht := a.pos
  have hz := a.zp
  have dd : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  have one : 1 ≤ d ^ 2 := one_le_pow₀ (by linarith)
  have sp : 0 < S := pos_of_mul_pos_right (by linarith only [se] : 0 < a.t ^ 2 * S)
    (sq_nonneg _)
  have zs : a.z * S ≤ 12 := by linarith only [su,mul_le_mul_of_nonneg_right a.upper sp.le]
  obtain ⟨U,hu,ll,lr⟩ := split_width hd scale low
  have un : (U : ℝ) ≤ N := by linarith only [ll,one]
  have main := swap (affine hd scale (le_refl a.t) (by linarith only [ht])
    (room scale (by linarith only [se] : 1 ≤ a.t ^ 2 * S)) hu)
  let F := a.t * (N + 1 : ℝ)
  have fp : 0 < F := by unfold F; positivity
  have fs : F ≤ 13 * d ^ 2 := by unfold F; linarith only [span scale up,a.small,one]
  have cap := narrow hd scale
    (show 500 * d ^ 2 ≤ W - U - a.z * S by linarith only [ll,near,zs,one])
    (by linarith only [lr,wn,one,mul_pos hz sp]) (add_pos sp fp)
    (by linarith only [su, mul_le_mul_of_nonneg_left fs (sq_nonneg a.t),
      congrArg (a.t * ·) scale, a.small])
  refine ((main.move 0 (-S)).union (cap.move U (-S))).mono ?_ ?_
  · have le : a.t * d * U ≤ 12 * d ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right (span scale up) dp.le,
        mul_le_mul_of_nonneg_left un (mul_pos ht dp).le]
    have e : a.z * F ^ 2 ≤ 169 := by
      linarith only [mul_le_mul a.upper (pow_le_pow_left₀ fp.le fs 2)
        (sq_nonneg F) (sq_nonneg a.t),congrArg (· ^ 2) scale]
    have gap : (W - U) * F + a.t * (U : ℝ) ^ 2 / 2 ≤
        a.t * (N : ℝ) ^ 2 / 2 + 1000000 * d ^ 2 := by
      have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr un) lr 2) ht.le
      have c := mul_le_mul_of_nonneg_right wn fp.le
      unfold F at c ⊢
      linarith only [r,congrArg (· * d ^ 2) scale,c,span scale up,
        mul_nonneg ht.le (Nat.cast_nonneg U),one]
    linarith only [gap,le,e,dd,one]
  rintro x y ⟨x0,x1,y0,y1⟩
  rcases le_total x (U : ℝ) with l | l
  · left
    simp only [wall,sub_zero]
    exact ⟨by linarith only [y0], by linarith only [y1], x0, l⟩
  · have zt : a.z * a.t < 1 := by
      linarith only [mul_le_mul_of_nonneg_left (show a.t ≤ 1 by linarith only [a.small])
        hz.le, a.zt,a.small]
    have xn : x ≤ N + (1 : ℝ) := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr zt)
      linarith only [x1,wn,mul_le_mul_of_nonneg_left y1 hz.le,
        mul_le_mul_of_nonneg_left up ht.le,
        mul_le_mul_of_nonneg_right a.upper (mul_nonneg ht.le (Nat.cast_nonneg N)),
        mul_le_mul_of_nonneg_right a.zt ht.le,a.tiny,a.small]
    exact Or.inr ⟨sub_nonneg.mpr l,by linarith only [x1],by linarith only [y0],
      by unfold F; linarith only [y1,mul_le_mul_of_nonneg_left xn ht.le]⟩

theorem start (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    {N : ℕ} {W S : ℝ} (low : 1 / 4 ≤ a.t ^ 2 * N) (up : a.t ^ 2 * N ≤ 12)
    (near : N - 4 ≤ W) (wn : W ≤ N) (se : a.t ^ 2 * S = 10) :
    Build univ (W * S - a.z * S ^ 2 / 2 + a.t * (N : ℝ) ^ 2 / 2 + 5000000 * d ^ 3)
      (initial W S a.z a.t) :=
  start_interval hd scale low up near wn se.ge (by linarith only [se])

end SquarePacking.SquareCovering.Profile
