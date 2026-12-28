module

public import SquarePacking.WastedSpace.FourAngles.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Filling a short strip under an arbitrary small slope

Round the reciprocal slope up, so the resulting wall lies inside the strip.
Integer height lets the part to the left of the wall be tiled exactly.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger

open Staircase FourAngles

variable {a p w : ℝ}

/-- With a²p between 1 and 2 we need order a² slots. The rounding
error in the slope is at most 4/a⁴. -/
private theorem round_down (large : 2 ^ 34 ≤ a) (lo : 1 ≤ a ^ 2 * p)
    (hi : a ^ 2 * p ≤ 2) :
    ∃ f : Frame, Scale f ∧ (f.m : ℝ) ≤ 2 * a ^ 2 ∧ f.t ≤ p ∧
      (p - f.t) * a ^ 4 ≤ 4 ∧ rate f * a ≤ 12 := by
  have pa : 0 < a := by linarith
  have big := pow_le_pow_left₀ (by norm_num) large 2
  have pp := pos_of_mul_pos_right (zero_lt_one.trans_le lo) (sq_nonneg _)
  let m := ⌈1 / p⌉₊
  have l : 1 ≤ (m : ℝ) * p := (div_le_iff₀ pp).mp (Nat.le_ceil _)
  have u : (m : ℝ) * p ≤ 1 + p := by
    have b : (m : ℝ) - 1 ≤ 1 / p := (sub_lt_iff_lt_add.mpr
      (Nat.ceil_lt_add_one (one_div_pos.mpr pp).le)).le
    linarith only [(le_div_iff₀ pp).mp b]
  have low : a ^ 2 ≤ 2 * (m : ℝ) := by
    apply le_of_mul_le_mul_right _ pp
    linarith only [l,hi]
  have high : (m : ℝ) ≤ 2 * a ^ 2 := by
    apply le_of_mul_le_mul_right _ pp
    linarith only [u,lo,mul_le_mul_of_nonneg_right
      (show 1 ≤ a ^ 2 by linarith only [big]) pp.le]
  obtain ⟨f,eq,_,tm,_⟩ := reciprocal_frame m
    (by exact_mod_cast (show (100000000 : ℝ) ≤ m by linarith only [low,big]))
  rw [← eq] at l u low high
  have tp : f.t ≤ p := le_of_mul_le_mul_right
    (by linarith only [tm,l]) (by linarith only [f.mlarge] : (0 : ℝ) < f.m)
  have eta : eta f ≤ 1 / 256 := by
    apply eta_of_slope (by norm_num)
    linarith only [tm,mul_le_mul_of_nonneg_right low f.ht.le,
      mul_le_mul_of_nonneg_right big f.ht.le]
  refine ⟨f,⟨tm,eta⟩,high,tp,?_,?_⟩
  · have pt : p - f.t ≤ f.t * p := by
      linarith only [mul_le_mul_of_nonneg_left u f.ht.le,
        congrArg (fun t : ℝ => t * p) tm]
    have g : p - f.t ≤ p ^ 2 := by linarith only [pt,mul_le_mul_of_nonneg_right tp pp.le]
    linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ a ^ 4),
      pow_le_pow_left₀ (by positivity) hi 2]
  have h : f.p * a ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right (Layer.p_sq f) (sq_nonneg a),
      mul_le_mul_of_nonneg_right tp (sq_nonneg a),hi]
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right eta (mul_nonneg f.pnn pa.le),h,
    mul_nonneg f.pnn pa.le]

/-- The same wall can start at any larger width by preceding it with
whole columns. There is no error proportional to the width. -/
private theorem wide_wall {f : Frame} (s : Scale f) (wide : (f.m : ℝ) ≤ w) (h : ℕ) :
    Fits univ (f.trapezoid w h) (f.area w h - (rate f * h + 50 * f.m)) := by
  have b : startWidth f ≤ w := by
    have x := s.start.2
    unfold resetWidth at x
    linarith only [s.xs,f.ht,x,wide]
  let n := ⌊w - startWidth f⌋₊
  have mem : w - n ∈ Icc (startWidth f) (startWidth f + 1) :=
    ⟨by linarith only [Nat.floor_le (sub_nonneg.mpr b)],
      by linarith only [Nat.lt_floor_add_one (w - startWidth f)]⟩
  let A : Set ℝ := angles f
  let U := {z : Point | z ∈ f.trapezoid w h ∧ (n : ℝ) < z.1}
  have right : Fits A U (f.area (w - n) h - (rate f * h + 50 * f.m)) := by
    apply (wall s mem (Nat.cast_nonneg h)).move n 0
    rintro z ⟨a,b,c,d⟩
    unfold Frame.X at b
    simp only [U,mem_ofPred_eq,Frame.trapezoid,Frame.X,zero_add]
    exact ⟨⟨by positivity,by linarith,c,d⟩,by linarith⟩
  have base : box n h ⊆ f.trapezoid w h := by
    rintro z ⟨l,r,p,t⟩
    refine ⟨l,?_,p,t⟩
    unfold Frame.X
    linarith only [r,mul_pos f.ht p,mem.1,s.start.1,f.mlarge]
  have both := (Fits.grid (A := A) (by simp [A,angles]) n h).add right base
    (fun _ g => g.1) (fun _ x y => x.2.1.not_ge y.2.le)
  obtain ⟨k,g,number,_,inside,sep,_⟩ := both
  exact ⟨k,g,by unfold Frame.area at number ⊢; linarith,fun _ => mem_univ _,inside,sep,
    fun _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num⟩

/-- A strip of height at most a³ and slope of order a⁻² costs at most
114 a², independently of the excess width at its narrow end. -/
theorem strip (large : 2 ^ 34 ≤ a) (lo : 1 ≤ a ^ 2 * p) (hi : a ^ 2 * p ≤ 2)
    (wide : 2 * a ^ 2 ≤ w) (h : ℕ) (short : (h : ℝ) ≤ a ^ 3) :
    Fits univ {z : Point | 0 < z.1 ∧ z.1 < w + p * z.2 ∧ 0 < z.2 ∧ z.2 < h}
      (w * h + p * (h : ℝ) ^ 2 / 2 - 114 * a ^ 2) := by
  obtain ⟨f,s,size,tp,err,cost⟩ := round_down large lo hi
  apply (wide_wall s (size.trans wide) h).mono
  · rintro z ⟨l,r,b,t⟩
    unfold Frame.X at r
    exact ⟨l,by linarith only [r,mul_le_mul_of_nonneg_right tp b.le],b,t⟩
  have rate_nn : 0 ≤ rate f := by
    unfold rate
    exact mul_nonneg (by have := eta_pos f; positivity) f.pnn
  have gap : (p - f.t) * (h : ℝ) ^ 2 ≤ 4 * a ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right err (sq_nonneg a),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) short 2) (sub_nonneg.mpr tp)]
  unfold Frame.area
  linarith only [gap,size,mul_le_mul_of_nonneg_left short rate_nn,
    mul_le_mul_of_nonneg_right cost (sq_nonneg a)]

end SquarePacking.WastedSpace.BelowInteger
