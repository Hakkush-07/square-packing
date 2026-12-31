module

public import SquarePacking.SquareCovering.Profile.Board
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single slab when the desired error is small -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

/-- Close a square with an integer grid and two perpendicular bands.
The two stack costs, the four wall costs, and the area overshoot are
kept separate. -/
theorem two_bands {L δ H D E B : ℝ} {a : Timing} {m : ℕ}
    (hl : 1 ≤ L) (de : δ = ⌈L⌉₊ - L) (hh : 0 ≤ H)
    (l : 0 ≤ δ - m + H) (u : δ - m + H ≤ B) (bound : B ≤ 1) (dp : 0 < D)
    (space : 40 * D + 2 * H + 4 ≤ L)
    (cover_band : ∀ {X}, 40 * D + a.z * H + stretch a.z ≤ X →
      Build univ (X * H + X * a.z + 2 * E) (box X H)) :
    excess ⊤ L ≤ 2 * L * a.z + 5 * L * B + 4 * E := by
  have hz := a.zp
  have hL := zero_lt_one.trans_le hl
  have small : a.z ≤ 1 := by linarith only [a.zt,a.small]
  have ml : (m : ℝ) ≤ H + 1 := by linarith only [l,de,Nat.ceil_lt_add_one hL.le]
  have lt : m < ⌈L⌉₊ := by
    exact_mod_cast (show (m : ℝ) < ⌈L⌉₊ by
      linarith only [ml,space,hh,dp,Nat.le_ceil L])
  let G := ⌈L⌉₊ - m
  have hg : 0 < G := Nat.sub_pos_of_lt lt
  have ge : (G : ℝ) = ⌈L⌉₊ - (m : ℝ) := Nat.cast_sub lt.le
  have wide : 40 * D + a.z * H + stretch a.z ≤ G := by
    have b : stretch a.z ≤ 2 := by nlinarith only [stretch_one a.z,stretch_sq a.z,hz,small]
    linarith only [space,ml,b,ge,Nat.le_ceil L,mul_le_mul_of_nonneg_right small hh]
  let S := G + H
  have geq : L ≤ S := by unfold S; linarith only [ge,de,l]
  have le : S ≤ L + B := by unfold S; linarith only [ge,de,u]
  have base := Build.upright (A := univ) (mem_univ _) hg hg
  have top := (cover_band (X := S) (wide.trans (le_add_of_nonneg_right hh))).move 0 G
  have right := (cover_band wide).turn S 0
  have cover : Build univ (L ^ 2 + 2 * L * a.z + 5 * L * B + 4 * E) (box L L) := by
    refine ((base.union top).union right).mono ?_ ?_
    · have s2 : S ≤ 2 * L := by linarith only [le,bound,hl]
      have bp := l.trans u
      have area := mul_le_mul (show S - L ≤ B by linarith only [le])
        (show S + L ≤ 3 * L by linarith only [s2]) (by linarith only [hl,geq]) bp
      have st := mul_le_mul_of_nonneg_right le hz.le
      unfold S at area st ⊢
      linarith only [area,st,mul_nonneg hh hz.le,
        mul_le_mul_of_nonneg_left (small.trans hl) bp]
    rintro x y ⟨⟨x0,x1⟩,y0,y1⟩
    have xs := x1.trans geq
    have ys := y1.trans geq
    rcases le_total (G : ℝ) y with p | p
    · left; right
      simp only [box,sub_zero]
      exact ⟨⟨x0,xs⟩,sub_nonneg.mpr p,by unfold S at ys; linarith only [ys]⟩
    rcases le_total x (G : ℝ) with q | q
    · exact Or.inl (Or.inl ⟨⟨x0,q⟩,y0,p⟩)
    · right
      simp only [box,sub_zero]
      exact ⟨⟨y0,p⟩,sub_nonneg.mpr xs,by unfold S; linarith only [q]⟩
  obtain ⟨n,t,nt,_,hit⟩ := cover
  have count : CanCover ⊤ n L := ⟨t,fun p e => hit _ _ e,usesAtMost_top _⟩
  unfold excess
  linarith only [nt,Nat.cast_le (α := ℝ) |>.mpr count.number_le]

theorem build {L δ A d : ℝ} {a : Timing}
    (hl : 1 ≤ L) (de : δ = ⌈L⌉₊ - L) (gap : 4 * a.z ≤ δ)
    (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1) (size : d ^ 3 ≤ A)
    (short : 10000 * A ≤ d ^ 4) (stack : L * a.z = A)
    (balance : δ = a.z ^ 2 * (A * d ^ 2)) :
    excess ⊤ L ≤ 3000000000000 * A := by
  have dp : 0 < d := by linarith
  have hp : 0 < A := (pow_pos dp 3).trans_le size
  have ht := a.pos
  have hz := a.zp
  have hL := zero_lt_one.trans_le hl
  have one : 1 ≤ d := by linarith
  have big : 1000000 ≤ d ^ 2 := hd.trans (le_self_pow₀ one (by decide))
  have huge : 1000000 * d ^ 2 ≤ d ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg d)]
  have sq : a.t ^ 2 * d ^ 4 = 1 := by linarith only [congrArg (· ^ 2) scale]
  have sl : a.z * d ^ 4 ≤ 1 := by
    linarith only [sq,mul_le_mul_of_nonneg_right a.upper (pow_nonneg dp.le 4)]
  have room : A * d ^ 4 ≤ L := by
    linarith only [congrArg (· * d ^ 4) stack,mul_le_mul_of_nonneg_left sl hL.le]
  have small : a.z ≤ 1 := by linarith only [a.zt,a.small]
  obtain ⟨m,H,hm,hh,he,l,u,low,high⟩ := height small gap
  have tall : 100 ≤ a.t ^ 2 * H := by
    have v : A * d ^ 2 ≤ H := by
      rw [balance] at low
      exact le_of_mul_le_mul_left low (sq_pos_of_pos hz)
    have n : 100 * d ^ 4 ≤ H := by
      linarith only [v,mul_le_mul_of_nonneg_right (huge.trans size) (sq_nonneg d),
        pow_pos dp 4]
    linarith only [sq,mul_le_mul_of_nonneg_left n (sq_nonneg a.t)]
  have cost : a.t * H ≤ 3 * A := by
    have y : H ≤ 3 * A * d ^ 2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
      linarith only [high,balance]
    linarith only [mul_le_mul_of_nonneg_left y ht.le,congrArg (· * A) scale]
  have bound : a.t ^ 3 * H ≤ 1 / 1000 := by
    linarith only [mul_le_mul_of_nonneg_left short (sq_nonneg a.t),sq,
      mul_le_mul_of_nonneg_left cost (sq_nonneg a.t)]
  have pen : d ^ 4 * (m - H : ℝ) ≤ A := by
    have y := pow_le_pow_left₀ (mul_nonneg hz.le (pow_nonneg dp.le 4)) sl 2
    have pay : d ^ 2 * (d ^ 4 * δ) ≤ A := by
      rw [balance]
      linarith only [mul_le_mul_of_nonneg_right y hp.le]
    linarith only [pay,mul_le_mul_of_nonneg_right
      (show 1 ≤ d ^ 2 by linarith only [big]) (mul_nonneg (pow_nonneg dp.le 4)
        (show 0 ≤ δ by linarith only [hz,gap])),
      mul_le_mul_of_nonneg_left l (pow_nonneg dp.le 4)]
  have space : 40 * d ^ 4 + 2 * H + 4 ≤ L := by
    have h : H ≤ 3 * A * d ^ 2 := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [cost,congrArg (· * A) scale]
    linarith only [h,room,mul_le_mul_of_nonneg_right big (mul_nonneg hp.le (sq_nonneg d)),
      mul_le_mul_of_nonneg_right (show 1000000 ≤ A by linarith only [big,huge,size])
        (pow_nonneg dp.le 4),one_le_pow₀ (n := 4) one,mul_pos hp (sq_pos_of_pos dp)]
  have bands := two_bands (a := a) (E := 500000000000 * A) hl de hh l u small
    (pow_pos dp 4) space (fun wide => (band hd scale tall bound hm he size cost pen wide).mono
      (by linarith) (fun _ _ p => p))
  linarith only [bands,stack,hp]

end SquarePacking.SquareCovering.Profile
