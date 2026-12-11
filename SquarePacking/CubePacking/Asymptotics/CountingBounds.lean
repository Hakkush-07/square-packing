module

public import SquarePacking.HypercubePacking.OneDeletion
public import SquarePacking.HypercubePacking.WallFrame
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The powers in the cubic selected-line counting estimates -/

public section
noncomputable section

open Filter

namespace SquarePacking.HypercubePacking

/-- The five costs from the selected lines at the scale δ = k^(-7/12). -/
@[expose] def cubicCountingCost (x D : ℝ) : ℝ :=
  D + D ^ (3 / 2 : ℝ) * x ^ (7 / 24 : ℝ) + D ^ (4 / 3 : ℝ) * x ^ (1 / 2 : ℝ) +
    D ^ (5 / 2 : ℝ) * x ^ (-17 / 24 : ℝ) + D ^ (7 / 4 : ℝ) * x ^ (5 / 48 : ℝ)

/-- The selected-line estimate for actual strict packings. -/
@[expose] def CubicCountingEstimate (A : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (s : ℝ), Packing 3 (Fin n) s → 0 ≤ s → s < k →
    (k : ℝ) ^ 2 ≤ A * cubicCountingCost k ((k : ℝ) ^ 3 - n)

/-- Every tile has an intrinsic axis parallel to some coordinate axis of the container.
Each tile can choose its own pair of axes. -/
@[expose] def Packing.LocallyAxial {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) : Prop :=
  ∀ i, ∃ a j, |(P.tile i).heightRow a j| = 1

/-- The three costs from the single-scale axial counting argument. -/
@[expose] def axialCountingCost (x D : ℝ) : ℝ :=
  D + D ^ (2 : ℕ) * x ^ (-1 / 2 : ℝ) + D ^ (3 / 2 : ℝ) * x ^ (1 / 4 : ℝ)

@[expose] def AxialCountingEstimate (A : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (s : ℝ) (P : Packing 3 (Fin n) s), 0 ≤ s → s < k →
    P.LocallyAxial → (k : ℝ) ^ 2 ≤ A * axialCountingCost k ((k : ℝ) ^ 3 - n)

private theorem scaled_cost {x D c a p q : ℝ} (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hsmall : D ≤ c * x ^ a)
    (hp : 1 ≤ p) (he : a * p + q ≤ 2) : D ^ p * x ^ q ≤ c * x ^ 2 := by
  have hx₀ : 0 < x := by linarith
  calc
    _ ≤ (c * x ^ a) ^ p * x ^ q := by gcongr
    _ = c ^ p * x ^ (a * p + q) := by
      rw [Real.mul_rpow hc (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le,
        Real.rpow_add hx₀]; ring
    _ ≤ c * x ^ (2 : ℝ) := mul_le_mul (Real.rpow_le_self_of_le_one hc hc' hp)
      (Real.rpow_le_rpow_of_exponent_le hx he) (Real.rpow_nonneg hx₀.le _) hc
    _ = c * x ^ 2 := by norm_num

private theorem counting_constant {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ A * (5 * c) < 1 := by
  refine ⟨1 / (1 + 5 * A), by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  linarith

private theorem cubic_power {A c x D : ℝ} (hA : 0 < A) (hc : 0 < c) (hc' : c ≤ 1)
    (hAc : A * (5 * c) < 1) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (h : x ^ 2 ≤ A * cubicCountingCost x D) : c * x ^ (13 / 12 : ℝ) ≤ D := by
  by_contra! hsmall
  have cost (p q : ℝ) := scaled_cost (p := p) (q := q) hx hD hc.le hc' hsmall.le
  have h₁ := cost (p := 1) (q := 0) (by norm_num) (by norm_num)
  simp only [Real.rpow_one, Real.rpow_zero, mul_one] at h₁
  have h₂ := cost (p := 3 / 2) (q := 7 / 24) (by norm_num) (by norm_num)
  have h₃ := cost (p := 4 / 3) (q := 1 / 2) (by norm_num) (by norm_num)
  have h₄ := cost (p := 5 / 2) (q := -17 / 24) (by norm_num) (by norm_num)
  have h₅ := cost (p := 7 / 4) (q := 5 / 48) (by norm_num) (by norm_num)
  have hb : cubicCountingCost x D ≤ (5 * c) * x ^ 2 := by unfold cubicCountingCost; linarith
  have hh := h.trans (mul_le_mul_of_nonneg_left hb hA.le)
  have hpos : 0 < x ^ 2 := by positivity
  linarith [mul_lt_mul_of_pos_right hAc hpos]

private theorem axial_power {A c x D : ℝ} (hA : 0 < A) (hc : 0 < c) (hc' : c ≤ 1)
    (hAc : A * (5 * c) < 1) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (h : x ^ 2 ≤ A * axialCountingCost x D) : c * x ^ (7 / 6 : ℝ) ≤ D := by
  by_contra! hsmall
  have cost (p q : ℝ) := scaled_cost (p := p) (q := q) hx hD hc.le hc' hsmall.le
  have h₁ := cost (p := 1) (q := 0) (by norm_num) (by norm_num)
  simp only [Real.rpow_one, Real.rpow_zero, mul_one] at h₁
  have h₂ := cost (p := 2) (q := -1 / 2) (by norm_num) (by norm_num)
  norm_num only [Real.rpow_two] at h₂
  have h₃ := cost (p := 3 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
  have hb : axialCountingCost x D ≤ (5 * c) * x ^ 2 := by
    unfold axialCountingCost
    linarith [show 0 ≤ c * x ^ 2 by positivity]
  have hh := h.trans (mul_le_mul_of_nonneg_left hb hA.le)
  have hpos : 0 < x ^ 2 := by positivity
  linarith [mul_lt_mul_of_pos_right hAc hpos]

/-- A lower bound for the number of deletions in every strict packing transfers
to the threshold c*, with the one-tile offset accounted for. -/
theorem cStar_three_lower_of_strict_count {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (bound : ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (s : ℝ), Packing 3 (Fin n) s → 0 ≤ s → s < k →
      c * f k ≤ (k : ℝ) ^ 3 - n) :
    ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop, b * f k ≤ (cStar 3 k : ℝ) := by
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [bound, eventually_ge_atTop 2] with k hb hk
  have hk₀ : 0 < k := by omega
  obtain ⟨s, ⟨hs, ⟨P⟩⟩, hsk⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (d := 3) hk₀)
  have h := hb _ s P hs hsk
  have he := congrArg (Nat.cast : ℕ → ℝ) (packingDeficiency_eq_cStar_add_one (d := 3) hk₀)
  simp only [packingDeficiency, Nat.cast_sub (strictPackingNumber_le_pow 3 k), Nat.cast_pow,
    Nat.cast_add_one] at he
  have hone := (le_cStar_iff (d := 3) hk₀ (Nat.one_le_pow 3 k hk₀)).mpr
    (minimumSide_pow_sub_one (by decide : 2 ≤ 3) hk)
  have hone' : (1 : ℝ) ≤ cStar 3 k := by exact_mod_cast hone
  linarith

/-- The exponent in Theorem 1 follows from the selected-line counting estimate. -/
theorem cStar_three_thirteen_twelfths_of_counting {A : ℝ} (hA : 0 < A)
    (count : CubicCountingEstimate A) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (13 / 12 : ℝ) ≤ (cStar 3 k : ℝ) := by
  obtain ⟨c, hc, hc', hAc⟩ := counting_constant hA
  apply cStar_three_lower_of_strict_count hc
  filter_upwards [count, eventually_ge_atTop 1] with k hb hk
  intro n s P hs hsk
  have hv := (P.card_le_volume hs).trans (pow_le_pow_left₀ hs hsk.le 3)
  exact cubic_power hA hc hc' hAc (by exact_mod_cast hk) (by simpa using hv) (hb n s P hs hsk)

/-- The stronger exponent for locally axial packings follows from the corresponding
single-scale counting estimate. -/
theorem locallyAxial_seven_sixths_of_counting {A : ℝ} (hA : 0 < A)
    (count : AxialCountingEstimate A) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (s : ℝ) (P : Packing 3 (Fin n) s),
      0 ≤ s → s < k → P.LocallyAxial → c * (k : ℝ) ^ (7 / 6 : ℝ) ≤ (k : ℝ) ^ 3 - n := by
  obtain ⟨c, hc, hc', hAc⟩ := counting_constant hA
  refine ⟨c, hc, ?_⟩
  filter_upwards [count, eventually_ge_atTop 1] with k hb hk
  intro n s P hs hsk axial
  have hv := (P.card_le_volume hs).trans (pow_le_pow_left₀ hs hsk.le 3)
  exact axial_power hA hc hc' hAc (by exact_mod_cast hk) (by simpa using hv) (hb n s P hs hsk axial)

end SquarePacking.HypercubePacking
