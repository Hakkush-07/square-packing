module

public import SquarePacking.SquareCovering.Sharp.Errors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The leading upper coefficient for unrestricted square covering -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering

open Sharp Filter

/-- Uniform in the fractional part, including integer sides. The numerical
constant on the remainder is deliberately coarse to include the finite range. -/
theorem sharp_upper {L : ℝ} (hl : 1 ≤ L) :
    excess ⊤ L ≤ Sharp.coefficient * (L ^ (3 / 5 : ℝ) * (⌈L⌉₊ - L) ^ (2 / 5 : ℝ)) +
      10 ^ 13 * L ^ (11 / 20 : ℝ) := by
  let δ := (⌈L⌉₊ : ℝ) - L
  have hp := zero_lt_one.trans_le hl
  have hd : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil _)
  have d : δ ≤ 1 := by unfold δ; linarith only [Nat.ceil_lt_add_one hp.le]
  have k := coefficient_pos
  have free : 0 ≤ Sharp.coefficient * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) := by positivity
  have bb : 0 ≤ L ^ (11 / 20 : ℝ) := by positivity
  change excess ⊤ L ≤ Sharp.coefficient * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) + _
  rcases le_total L (10 ^ 140) with small | large
  · have bound : L ^ (1 / 20 : ℝ) ≤ 10 ^ 7 := by
      apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num at small ⊢
      exact small
    have v : L ^ (11 / 20 : ℝ) * L ^ (1 / 20 : ℝ) = L ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    linarith only [free,bb,v,mul_le_mul_of_nonneg_left bound bb,excess_three_fifths_upper le_top hl]
  rcases le_total (L * δ ^ 2) 1 with near | gap
  · have x : L * δ ≤ L ^ (11 / 20 : ℝ) := by
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hl (by norm_num :
        (1 / 2 : ℝ) ≤ 11 / 20))
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
      linarith only [mul_le_mul_of_nonneg_left near hp.le]
    have grid : excess ⊤ L ≤ 3 * L * δ := excess_le_grid_gap le_top hl
    linarith only [grid,x,free,bb]
  have pos : 0 < δ := hd.lt_of_ne (by rintro e; rw [← e] at gap; norm_num at gap)
  obtain ⟨u,_,eq,bill⟩ := estimate large (δ := δ) rfl pos gap
  linarith only [bill,additive hl pos d gap eq,bb]

/-- The normalized excess is eventually at most `K + ε` whenever
`Δ L^(3/7)` tends to infinity. This includes moving fractional parts. -/
theorem sharp_upper_relative {α : Type*} {l : Filter α} {L : α → ℝ}
    (hl : Tendsto L l atTop)
    (apart : Tendsto (fun i => (⌈L i⌉₊ - L i) * L i ^ (3 / 7 : ℝ)) l atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in l, excess ⊤ (L i) / (L i ^ (3 / 5 : ℝ) * (⌈L i⌉₊ - L i) ^ (2 / 5 : ℝ)) ≤
      Sharp.coefficient + ε := by
  have pk := coefficient_pos
  let R := 10000000000 * Sharp.coefficient / ε
  have pr : 0 < R := by unfold R; positivity
  have re : R * ε = 10000000000 * Sharp.coefficient := div_mul_cancel₀ _ pe.ne'
  filter_upwards [hl.eventually (eventually_ge_atTop (10 ^ 140)),
    hl.eventually (eventually_ge_atTop (96 * R ^ 20)), apart.eventually (eventually_ge_atTop 1),
    apart.eventually (eventually_ge_atTop (96 ^ 3 * R ^ 10))] with i large size far huge
  let δ := (⌈L i⌉₊ : ℝ) - L i
  have pos : 1 ≤ L i := by linarith only [large]
  have hp := zero_lt_one.trans_le pos
  change 1 ≤ δ * L i ^ (3 / 7 : ℝ) at far
  have hd : 0 < δ := pos_of_mul_pos_left (zero_lt_one.trans_le far) (by positivity)
  have d : δ ≤ 1 := by unfold δ; linarith only [Nat.ceil_lt_add_one hp.le]
  obtain ⟨u,up,eq,bill⟩ := estimate large (δ := δ) rfl hd (transition pos far)
  have hu : 0 < u := by linarith only [up]
  have err := relative hp hd d hu eq size (huge.trans (le_self_pow₀ far (by decide : 7 ≠ 0)))
  let X := L i ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)
  have lead : Sharp.coefficient * X = 160 * δ * u ^ 12 := normalized hp hd hu eq
  have pay : 10000000000 * (δ * u ^ 11 + u ^ 6) ≤ ε * X := by
    apply le_of_mul_le_mul_left _ pr
    linarith only [err,lead,congrArg (· * X) re,mul_nonneg hd.le (pow_nonneg hu.le 12)]
  change excess ⊤ (L i) / X ≤ _
  apply (div_le_iff₀ (show 0 < X by unfold X; positivity)).mpr
  change excess ⊤ (L i) ≤ Sharp.coefficient * X + _ at bill
  linarith only [bill,pay]

end SquarePacking.SquareCovering
