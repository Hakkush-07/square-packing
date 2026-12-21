module

public import SquarePacking.WastedSpace.TiltScales.Tails.Counts
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both powers forced by a sharp tail -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Real TiltScales

variable {L C c : ℝ} {n : ℕ}

/-- The upper tail at a sufficiently large multiple of x cannot account
for all the tiles counted at x. -/
private theorem witness (hC : 0 < C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {L x : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → P.waste ≤ C * cost L → threshold L (2 / 5) ≤ x →
      c * cost L ^ 2 ≤ P.tiltTail x * x ^ (3 / 2 : ℝ) →
      ∃ i, x ≤ (P.tile i).inclination ∧ (P.tile i).inclination ≤ K * x := by
  obtain ⟨D,hd,tail⟩ := tiltTail_bound
  let M := 1 + C
  have hm : 1 ≤ M := by unfold M; linarith
  let k := 1 + D * M ^ 2 / c
  have hk : 1 ≤ k := by unfold k; linarith [show 0 < D * M ^ 2 / c by positivity]
  have kp := zero_lt_one.trans_le hk
  have cut : D * M ^ 2 < c * k ^ 3 := by
    have a : D * M ^ 2 / c < k ^ 3 :=
      (show D * M ^ 2 / c < k by unfold k; linarith).trans_le (le_self_pow₀ hk (by decide))
    linarith [(div_lt_iff₀ hc).mp a]
  refine ⟨k ^ 2,by positivity,?_⟩
  intro L x n P hl waste lo hit
  have lp := zero_lt_one.trans_le hl
  have rp : 1 ≤ cost L := Real.one_le_rpow hl (by norm_num)
  have xp := (threshold_pos lp _).trans_le lo
  let s := k * √x
  have eq : s ^ 2 = k ^ 2 * x := by unfold s; rw [mul_pow, sq_sqrt xp.le]
  have size : 1 ≤ cost L * √x ^ 3 := by
    rw [← sqrt_cube xp.le]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (threshold_pos lp _).le lo (by norm_num : (0 : ℝ) ≤ 3 / 2)) (zero_le_one.trans rp))
    unfold threshold cost
    rw [← Real.rpow_mul lp.le, ← Real.rpow_add lp]
    norm_num
  have big : 1 ≤ M * cost L := one_le_mul_of_one_le_of_one_le hm rp
  have bound := waste.trans (mul_le_mul_of_nonneg_right (show C ≤ M by unfold M; linarith)
    (zero_le_one.trans rp))
  have grow : 1 ≤ M * cost L * s ^ 3 :=
    size.trans (mul_le_mul (le_mul_of_one_le_left (zero_le_one.trans rp) hm)
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_mul_of_one_le_left (sqrt_nonneg _) hk) 3)
      (by positivity) (zero_le_one.trans big))
  have high := tail lp lp P big bound (show 0 < s by unfold s; positivity) grow
  by_contra! none
  have le : (P.tiltTail x : ℝ) ≤ P.tiltTail (s ^ 2) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,eq.trans_le (none i b).le⟩
  rw [sqrt_cube xp.le] at hit
  rw [show s ^ 3 = k ^ 3 * √x ^ 3 from mul_pow ..] at high
  have r := mul_lt_mul_of_pos_right cut (pow_pos (zero_lt_one.trans_le rp) 2)
  linarith only [r, high, mul_le_mul_of_nonneg_right hit (pow_pos kp 3).le,
    mul_le_mul_of_nonneg_right le (show 0 ≤ k ^ 3 * √x ^ 3 by positivity)]

def Band (P : Packing (Fin n) L L) (a d b : ℝ) :=
  ∃ i, a * threshold L b ≤ (P.tile i).inclination ∧
    (P.tile i).inclination ≤ d * threshold L b

theorem Band.widen {P : Packing (Fin n) L L} {a d b u v : ℝ} (h : Band P a d b)
    (hl : 0 < L) (lo : u ≤ a) (hi : d ≤ v) : Band P u v b := by
  obtain ⟨i,l,r⟩ := h
  have p := (threshold_pos hl b).le
  exact ⟨i,(mul_le_mul_of_nonneg_right lo p).trans l,r.trans (mul_le_mul_of_nonneg_right hi p)⟩

theorem forced {B : Finset ℝ} (valid : Valid B) (hC : 0 < C) (hc : 0 < c) :
    ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ L in atTop, ∀ {n : ℕ} (P : Packing (Fin n) L L),
      P.waste ≤ C * cost L → Sharp P B c → ∀ b ∈ B, Band P a d b ∧ Band P a d (b / 2) := by
  obtain ⟨K,kp,atX⟩ := witness hC hc
  obtain ⟨p,q,u,δ,hp,hq,hu,hd,atRoot⟩ := fourth_tilt_scale hC hc
  have tiny : ∀ᶠ L in atTop, ∀ b ∈ B, threshold L b ≤ δ :=
    (eventually_all_finset B).mpr fun b hb => (small (valid b hb).1).eventually (ge_mem_nhds hd)
  refine ⟨min 1 p,by positivity,max K q,lt_max_of_lt_left kp,?_⟩
  filter_upwards [tiny,eventually_ge_atTop 1] with L sm hl
  intro n P waste hits b hb
  have lp := zero_lt_one.trans_le hl
  have x := threshold_pos lp b
  have ge : threshold L (2 / 5) ≤ threshold L b :=
    Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg (valid b hb).2)
  obtain ⟨i,l,h⟩ := atX P hl waste ge (hits b hb)
  have low : Band P 1 K b := ⟨i,by rwa [one_mul],h⟩
  rw [threshold,← neg_div] at ge
  have high := (atRoot P hl waste ge (sm _ hb) (hits b hb)).2
  have a := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) high)
    (Real.rpow_nonneg x.le _)
  obtain ⟨j,lo,hi⟩ := tile_in_band a
  have above : Band P p q (b / 2) := by
    rw [Band,half lp]
    exact ⟨j,lo.le,hi⟩
  exact ⟨low.widen lp (min_le_left ..) (le_max_left ..),
    above.widen lp (min_le_right ..) (le_max_right ..)⟩

end SquarePacking.WastedSpace.Tails
