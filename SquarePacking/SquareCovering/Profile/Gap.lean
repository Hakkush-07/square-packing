module

public import SquarePacking.SquareCovering.Profile.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-sided inequality for covering excess -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {L B H : ℝ}

private theorem short (hl : 0 < L) (hb : 1 ≤ B) (hh : 1 ≤ H) (side : L ≤ H * B ^ 5) :
    L ≤ H ^ 2 * price B L := by
  have b := zero_lt_one.trans_le hb
  have p := zero_lt_one.trans_le hh
  rw [price, mul_min_of_nonneg _ _ (sq_nonneg _)]
  refine le_min ?_ ?_
  · rw [← mul_div_assoc, le_div_iff₀ hl]
    linarith only [pow_le_pow_left₀ hl.le side 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 10 ≤ 11)) (sq_nonneg H)]
  · apply (sq_le_sq₀ hl.le (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [pow_le_pow_left₀ hl.le side 3,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by decide : 3 ≤ 4)) (pow_nonneg b.le 15)]

theorem large_gap :
    ∃ C > (0 : ℝ), ∃ B₀ ≥ (1 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L B : ℝ},
      1 ≤ L → Covers t (rect L L) → B₀ ≤ B → (n : ℝ) - L ^ 2 ≤ B ^ 3 →
      L * (⌈L⌉₊ - L) ≤ C * (B ^ 3 + price B L) := by
  obtain ⟨K, hk, run⟩ := localize
  let H := K+1
  have hh : 1 ≤ H := le_add_of_nonneg_left hk.le
  have p := zero_lt_one.trans_le hh
  obtain ⟨C, hc, T, ht, bal⟩ := balanced_energy hh
  refine ⟨H ^ 2 + 8 * C + K * H, by positivity, T, ht,
    fun {n t L B} hl c big he => ?_⟩
  have hb := ht.trans big
  have b := zero_lt_one.trans_le hb
  have l := zero_lt_one.trans_le hl
  have pp := price_nonneg b.le l.le
  have pos := add_nonneg (pow_nonneg b.le 3) pp
  rcases le_total L (H * B ^ 5) with side | side
  · have d : L * (⌈L⌉₊ - L) ≤ L :=
      mul_le_of_le_one_right l.le (by linarith only [Nat.ceil_lt_add_one l.le])
    linarith only [d, short l hb hh side, mul_nonneg (sq_nonneg H) (pow_nonneg b.le 3),
      mul_nonneg hc.le pos, mul_nonneg (mul_nonneg hk.le p.le) pos]
  let a := H * (B ^ 3 / L)
  have sm : a ≤ 1 := by
    rw [show a = H * B ^ 3 / L by unfold a; ring, div_le_one l]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 3 ≤ 5)) p.le).trans side
  have tough : K * B ^ 3 ≤ a * L := by
    rw [show a * L = H * B ^ 3 by unfold a; field_simp]
    exact mul_le_mul_of_nonneg_right (by unfold H; linarith) (by positivity)
  have z := run hl c (one_le_pow₀ hb) he (by unfold a; positivity) sm tough
  have e := bal hl c big he side
  have g := price_low l hb ((le_mul_of_one_le_left (by positivity) hh).trans side)
  have pay : B ^ 3 + a * (B ^ 3)^2 ≤ H * (B ^ 3 + price B L) := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left g p.le,
      mul_le_mul_of_nonneg_right hh (pow_nonneg b.le 3)]
  linarith only [z, e, mul_le_mul_of_nonneg_left pay hk.le, mul_nonneg (sq_nonneg H) pos]

theorem price_eq (hb : 0 ≤ B) (L : ℝ) :
    price B L = min ((B ^ 3) ^ (11 / 3 : ℝ) / L)
      ((B ^ 3) ^ (5 / 2 : ℝ) / √L) := by
  have r : (B ^ 3) ^ (11 / 3 : ℝ) = B ^ 11 := by
    rw [← Real.rpow_natCast_mul hb]
    norm_num
  have d : (B ^ 3) ^ (5 / 2 : ℝ) = B ^ 6 * √(B ^ 3) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← Real.rpow_mul_natCast (pow_nonneg hb 3), mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    ring
  rw [r, d, price, Real.sqrt_div (by positivity), mul_div_assoc]

end SquarePacking.SquareCovering.Profile

namespace SquarePacking.SquareCovering

open Profile

/-- The one-sided inequality. Both powers hold with the same constant,
uniformly over the orientation budget and the gap to the next integer. -/
theorem excess_gap :
    ∃ C > (0 : ℝ), ∀ {b : ℕ∞} {L : ℝ}, 1 ≤ b → 1 ≤ L →
      let E := excess b L
      L * (⌈L⌉₊ - L) ≤ C * (E + min (E ^ (11 / 3 : ℝ) / L) (E ^ (5 / 2 : ℝ) / √L)) := by
  obtain ⟨K, hk, T, ht, large⟩ := large_gap
  obtain ⟨M, hm, small⟩ := excess_quadratic_lower
  have t := zero_lt_one.trans_le ht
  refine ⟨K + M * (1 + T ^ 3), by positivity, fun {b L} hb hl => ?_⟩
  intro E
  have l := zero_lt_one.trans_le hl
  have hn : 0 ≤ E := excess_nonneg hb l.le
  have pos : 0 ≤ min (E ^ (11/3 : ℝ) / L) (E ^ (5/2 : ℝ) / √L) :=
    le_min (by positivity) (by positivity)
  rcases le_total E (T^3) with low | high
  · have e : L * (⌈L⌉₊ - L) ≤ M * (E + E^2) := small hb hl
    linarith only [e, mul_le_mul_of_nonneg_left low (mul_nonneg hm.le hn),
      mul_nonneg hk.le (add_nonneg hn pos),
      mul_nonneg (by positivity : 0 ≤ M * (1 + T^3)) pos]
  let B := E ^ (1/3 : ℝ)
  have p : 0 ≤ B := by unfold B; positivity
  have be : B ^ 3 = E := by
    unfold B
    rw [← Real.rpow_mul_natCast hn]
    norm_num
  have top : T ≤ B := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) p (high.trans be.ge)
  obtain ⟨t, c, _⟩ := number_attained hb L
  have res := large hl c top be.ge
  rw [price_eq p L, be] at res
  exact res.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (add_nonneg hn pos))

end SquarePacking.SquareCovering
