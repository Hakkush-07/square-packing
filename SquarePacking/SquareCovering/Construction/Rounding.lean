module

public import SquarePacking.SquareCovering.Construction.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing integer band dimensions for a prescribed target -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

namespace Scale

variable (s : Scale)

theorem z_small : s.z ≤ 1 := by linarith [s.zp, s.p_small]

theorem beta_gap : s.β - 1 ≤ s.z := by
  nlinarith [s.b_up, s.z_small, s.hz]

/-- Increasing the number of tiles in a stack by one shortens the
combined side by `(β - 1) / β`. Stop just before crossing the target. -/
theorem choose_height {δ : ℝ} (gap : 2 * s.z ≤ δ) :
    ∃ (m : ℕ) (H : ℝ), 0 < m ∧ 0 ≤ H ∧ s.β * H + s.z = m ∧
      H ≤ m ∧ (m : ℝ) ≤ 24 * δ * (s.N : ℝ) ^ 2 ∧ 0 ≤ δ - m + H ∧ δ - m + H ≤ s.z := by
  have hd : 0 ≤ δ := by linarith [s.hz]
  have pos := sub_pos.mpr s.bs
  let t := (s.β * δ - s.z) / (s.β - 1)
  have ht : 1 ≤ t := (le_div_iff₀ pos).mpr (by
    linarith only [gap, s.beta_gap, mul_le_mul_of_nonneg_right s.bs.le hd])
  let m := ⌊t⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa using ht)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have lo : (m : ℝ) * (s.β - 1) ≤ s.β * δ - s.z :=
    (le_div_iff₀ pos).mp (Nat.floor_le (zero_le_one.trans ht))
  have hi : s.β * δ - s.z < (m + 1 : ℝ) * (s.β - 1) :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one t)
  let H := (m - s.z) / s.β
  have hh : 0 ≤ H := div_nonneg (sub_nonneg.mpr (s.z_small.trans hm')) s.hb.le
  have height : s.β * H + s.z = m := by
    unfold H
    rw [mul_div_cancel₀ _ s.hb.ne', sub_add_cancel]
  refine ⟨m, H, hm, hh, height, ?_, ?_, ?_, ?_⟩
  · linarith only [height, mul_le_mul_of_nonneg_right s.bs.le hh, s.hz]
  · have small : (m : ℝ) * s.z ^ 2 ≤ 6 * δ := by
      have bd : (m : ℝ) * (s.β - 1) ≤ 2 * δ := by
        linarith only [lo, s.hz, mul_le_mul_of_nonneg_right s.b_two hd]
      have pay := mul_le_mul bd (show s.β + 1 ≤ 3 by linarith [s.b_two])
        (by linarith [s.hb]) (by positivity)
      linarith only [pay, congrArg ((m : ℝ) * ·) s.sq]
    have r2 := pow_le_pow_left₀ ((Nat.cast_nonneg s.N).trans s.RN)
      (show s.R ≤ 2 * s.N by linarith [s.NR, s.large]) 2
    calc
      (m : ℝ) = (m : ℝ) * s.z ^ 2 * s.R ^ 2 := by rw [mul_assoc, ← mul_pow, s.reset]; ring
      _ ≤ 6 * δ * (2 * s.N : ℝ) ^ 2 := mul_le_mul small r2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · apply nonneg_of_mul_nonneg_right _ s.hb
    linarith only [lo, height]
  · apply le_of_mul_le_mul_left _ s.hb
    linarith only [hi, height, s.beta_gap, mul_le_mul_of_nonneg_right s.bs.le s.hz.le]

/-- With room for both bands, the excess is the sum of the stack cost,
the four end costs and the overhang of the enlarged square. -/
theorem tilted_bound {L δ : ℝ} (large : 50 * (s.N : ℝ) ^ 2 ≤ L)
    (deficit : δ = ⌈L⌉₊ - L) (gap : 2 * s.z ≤ δ) :
    excess 3 L ≤ 8 * L * s.z + 400 * s.N + 960 * s.r * δ * (s.N : ℝ) ^ 2 := by
  have n2 : 2 * (s.N : ℝ) ≤ (s.N : ℝ) ^ 2 := by nlinarith [s.large]
  have hL : 1 ≤ L := by linarith [s.large]
  have hd : δ ≤ 1 := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hL)]
  obtain ⟨m, H, hm, hh, height, hmH, cost, lo, hi⟩ := s.choose_height gap
  have m24 : (m : ℝ) ≤ 24 * (s.N : ℝ) ^ 2 := by
    linarith only [cost, mul_le_mul_of_nonneg_right hd (sq_nonneg (s.N : ℝ))]
  have room : m < ⌈L⌉₊ := by
    exact_mod_cast (show (m : ℝ) < ⌈L⌉₊ by linarith only [m24, large, n2, s.large, Nat.le_ceil L])
  let G := ⌈L⌉₊ - m
  have hg : 0 < G := Nat.sub_pos_of_lt room
  have geq : (G : ℝ) = (⌈L⌉₊: ℝ) - m := Nat.cast_sub room.le
  have wide : 2 * s.W + s.z * H + s.β ≤ G := by
    linarith only [geq, m24, hmH, s.WN, s.b_two, Nat.le_ceil L, n2, s.large, large,
      mul_le_mul_of_nonneg_right s.z_small hh]
  let S := G + H
  have cover : Build s.angles (S ^ 2 + 2 * S * s.z + 400 * s.N + 40 * s.r * H) (box S S) :=
    s.board hg hh hm height wide
  have le : L ≤ S := by unfold S; linarith only [lo, geq, deficit]
  have ub : S ≤ L + s.z := by unfold S; linarith only [hi, geq, deficit]
  have count := s.count (L := L) (cover.mono le_rfl (by
    rintro x y ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨a, b.trans le⟩, c, d.trans le⟩))
  have twice : S ≤ 2 * L := by linarith only [ub, hL, s.z_small]
  have area := mul_le_mul (show S - L ≤ s.z by linarith only [ub])
    (show S + L ≤ 3 * L by linarith only [twice]) (by linarith only [le, hL]) s.hz.le
  unfold excess
  linarith only [area, count, mul_le_mul_of_nonneg_right twice s.hz.le,
    mul_nonneg (zero_le_one.trans hL) s.hz.le,
    mul_le_mul_of_nonneg_left (hmH.trans cost) s.hr.le]

end Scale

end SquarePacking.SquareCovering.Construction
