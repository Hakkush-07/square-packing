module

public import SquarePacking.WastedSpace.Staircase.Ends
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing the walls of an aligned end -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- Extend a repeating staircase to any wider trapezoid. An integer
number of upright columns brings the initial width into the interval
required by the first block. Short walls can use a single grid. -/
theorem wall_fit {f : Frame} (g : Wall f) {X H : ℝ} (wide : f.m + 1 ≤ X) (hh : 0 ≤ H) :
    Fits f.angles {z | 0 < z.1 ∧ z.1 < X + g.ν * z.2 ∧ 0 < z.2 ∧ z.2 < H}
      (X * H + g.ν * H ^ 2 / 2 - X - 11 * f.m ^ 2 * f.p - 50 * H * f.p) := by
  have xp : 0 ≤ X := by linarith [f.mlarge]
  rcases le_total H (2 * f.m) with h | h
  · apply (Fits.rectangle f.zero_mem xp hh).mono
    · rintro z ⟨x, u, y, v⟩
      exact ⟨x, u.trans (lt_add_of_pos_right _ (mul_pos g.pos y)), y, v⟩
    · have small : g.ν * H ≤ 3 := by
        linarith only [mul_le_mul g.le h hh f.ht.le, f.mhi, f.psmall]
      have t := mul_le_mul_of_nonneg_right small hh
      have q := mul_le_mul_of_nonneg_left f.mp (Nat.cast_nonneg f.m)
      linarith only [h, t, q, mul_nonneg hh f.pnn, f.mlarge]
  let n := ⌊X - g.pad - f.w⌋₊
  let W := X - g.pad - n
  have room : 0 ≤ X - g.pad - f.w := by linarith [g.pad_le, f.whi, f.psmall]
  have z : (n : ℝ) ≤ X - g.pad - f.w := Nat.floor_le room
  have wn : W ∈ Icc f.w (f.w + 1) := by
    have l : X - g.pad - f.w < n + 1 := Nat.lt_floor_add_one _
    unfold W
    exact ⟨by linarith, by linarith⟩
  have nx : (n : ℝ) ≤ X := by linarith [f.wlo, f.mlarge, g.pad_nn, f.pp]
  let U := {z : Point | n < z.1 ∧ z.1 < X + g.ν * z.2 ∧ 0 < z.2 ∧ z.2 < H}
  have side : Fits f.angles U (g.area W H - 11 * f.m ^ 2 * f.p - 50 * H * f.p) := by
    apply (g.end_fits wn h).move n 0
    rintro z ⟨x, u, y, v⟩
    simp only [U, mem_ofPred_eq, zero_add]
    unfold W at u
    exact ⟨by linarith, by linarith, y, v⟩
  apply Fits.lower (Fits.add (Fits.columns f.zero_mem n hh) side ?_ ?_ ?_)
  · unfold Wall.area W
    linarith only [nx]
  · rintro z ⟨x, u, y, v⟩
    exact ⟨x, (u.trans_le nx).trans (lt_add_of_pos_right _ (mul_pos g.pos y)), y, v⟩
  · rintro z ⟨x, u, y, v⟩
    exact ⟨(Nat.cast_nonneg _).trans_lt x, u, y, v⟩
  · exact fun _ a b => (not_lt.mpr b.1.le) a.2.1

/-- Both actual slopes use exactly the same two nonzero angles. Only
the integer block size depends on the actual slope. -/
theorem wall_uniform {q p ν α X H : ℝ} (hq : 10000 ≤ q)
    (pc : 0 < Real.cos α) (ps : Real.sin α = -p * Real.cos α)
    (pl : 19 / 10 ≤ p * q ^ 2) (pu : p * q ^ 2 ≤ 3)
    (le : ν ≤ p) (gap : (p - ν) * q ^ 3 ≤ 6 / 5)
    (lo : 2 * q ^ 2 ≤ X) (hi : X ≤ 64 * q ^ 2) (hn : 0 ≤ H) (hu : H ≤ 4 * q ^ 4) :
    Fits {0, α, Real.arccos (1 - p)}
      {z | 0 < z.1 ∧ z.1 < X + ν * z.2 ∧ 0 < z.2 ∧ z.2 < H}
      (X * H + ν * H ^ 2 / 2 - 1000 * q ^ 3) := by
  have qp : 0 < q := by linarith
  have qs : 10000 * q ≤ q ^ 2 := by nlinarith
  have vl : 9 / 5 ≤ ν * q ^ 2 := by
    apply le_of_mul_le_mul_right _ qp
    linarith only [gap, mul_le_mul_of_nonneg_right pl qp.le, hq]
  have vp := pos_of_mul_pos_left (by linarith : 0 < ν * q ^ 2) (sq_nonneg q)
  have pp := vp.trans_le le
  have small : p ≤ 1 / 1000000 := by
    apply le_of_mul_le_mul_right _ (pow_pos qp 2)
    linarith
  let m := ⌈1 / ν⌉₊
  have ml : 1 ≤ ν * m := by
    rw [mul_comm]
    exact (div_le_iff₀ vp).mp (Nat.le_ceil _)
  have mh : ν * m ≤ 1 + ν := by
    have c := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (show 0 ≤ 1 / ν by positivity)) vp
    rw [mul_add, mul_one_div_cancel vp.ne'] at c
    unfold m
    linarith
  have mq : (m : ℝ) ≤ 3 / 5 * q ^ 2 := by
    apply le_of_mul_le_mul_left _ vp
    linarith
  let γ := Real.arccos (1 - p)
  have cos : Real.cos γ = 1 - p := Real.cos_arccos (by linarith) (by linarith)
  have sn : 0 ≤ Real.sin γ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have sq : (Real.sin γ * q) ^ 2 = (2 - p) * (p * q ^ 2) := by
    have h := Real.cos_sq_add_sin_sq γ
    rw [cos] at h
    linear_combination q ^ 2 * h
  have sl : 9 / 5 ≤ Real.sin γ * q := by
    have h := mul_le_mul (show 19 / 10 ≤ 2 - p by linarith) pl (by norm_num) (by linarith)
    nlinarith only [sq, h, mul_nonneg sn qp.le]
  have su : Real.sin γ * q ≤ 3 := by
    nlinarith only [sq, pu, mul_nonneg pp.le (mul_nonneg pp.le (sq_nonneg q))]
  have size : p * m ≤ 1 + Real.sin γ / 2 := by
    have vs : ν * q ≤ 1 / 10 := by
      apply le_of_mul_le_mul_right _ qp
      linarith [mul_le_mul_of_nonneg_right le (sq_nonneg q)]
    have diff := mul_le_mul_of_nonneg_left mq (sub_nonneg.mpr le)
    apply le_of_mul_le_mul_right _ qp
    linarith only [mul_le_mul_of_nonneg_right diff qp.le, gap, sl, vs,
      mul_le_mul_of_nonneg_right mh qp.le]
  let f : Frame := ⟨p, α, γ, m, pp, small, pc, ps, cos, sn,
    ml.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)), size⟩
  let g : Wall f := ⟨ν, vp, le, ml⟩
  have h := wall_fit g (X := X) (by change (m : ℝ) + 1 ≤ X; linarith) hn
  apply Fits.lower h
  have c : (m : ℝ) ^ 2 ≤ q ^ 4 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg m)
      (show (m : ℝ) ≤ q ^ 2 by linarith) 2]
  have b : q ^ 4 * Real.sin γ ≤ 3 * q ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right su (pow_nonneg qp.le 3)]
  dsimp only [g, f, Frame.p]
  linarith only [mul_le_mul_of_nonneg_right c sn, mul_le_mul_of_nonneg_right hu sn,
    hi, b, mul_le_mul_of_nonneg_right hq (sq_nonneg q), sq_nonneg q]

end SquarePacking.WastedSpace.CompressionAngles
