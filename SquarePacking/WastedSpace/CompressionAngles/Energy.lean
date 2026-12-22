module

public import SquarePacking.WastedSpace.TiltScales.Simultaneous
public import SquarePacking.WastedSpace.BoundedTilt.Energy
public import SquarePacking.Deficiency.CompressionNecessity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering truncated angular energy from a strict compression -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.CompressionAngles

variable {C x : ℝ}

/-- Divide the height estimate by the waste scale. The compression
only needs to be strict in one coordinate. -/
theorem necessary (hC : 0 < C) :
    ∃ A > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {x : ℝ} {k n : ℕ} (P : Packing (Fin n) k k),
      1 ≤ x → 0 < k → P.StrictlyCompressed → P.waste ≤ C * x ^ 6 →
      ∀ {u : ℝ}, 0 < u → u ≤ η →
      (k : ℝ) ≤ A * (x ^ 12 / u + x ^ 6 * P.smallAngleEnergy u) := by
  obtain ⟨D, K, δ, hD, hK, hd, comp⟩ := exists_smallAngleNecessity
  let A := C ^ 2 + K * C ^ 2 + C
  refine ⟨D * A, by unfold A; positivity, min 1 (δ * K), by positivity, ?_⟩
  intro x k n P hx hk hp hw u hu small
  obtain ⟨h1, h2⟩ := le_min_iff.mp small
  have ep := zero_le_one.trans (P.one_le_waste_of_strictlyCompressed hk hp)
  have eq := comp hk hk P hp (u / K) (by positivity) ((div_le_iff₀ hK).mpr h2)
  rw [mul_div_cancel₀ _ hK.ne', div_div_eq_mul_div] at eq
  have power := pow_le_pow_left₀ ep hw 2
  have lt : P.waste ^ 2 ≤ C ^ 2 * x ^ 12 / u := by
    rw [le_div_iff₀ hu]
    linarith only [power, mul_le_mul_of_nonneg_left h1 (sq_nonneg P.waste)]
  have cost : P.waste ^ 2 * K / u ≤ K * C ^ 2 * x ^ 12 / u := by
    apply div_le_div_of_nonneg_right _ hu.le
    linarith only [mul_le_mul_of_nonneg_right power hK.le]
  have nn := P.smallAngleEnergy_nonneg u
  have h : C ≤ A := le_add_of_nonneg_left (by positivity)
  have t : P.waste ≤ A * x ^ 6 := hw.trans (by gcongr)
  apply eq.trans
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD.le
  have left : P.waste ^ 2 + P.waste ^ 2 * K / u ≤ A * (x ^ 12 / u) := by
    apply (add_le_add lt cost).trans
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hu.le
    unfold A
    linarith only [show 0 ≤ C * x ^ 12 by positivity]
  rw [mul_add A, ← mul_assoc A (x ^ 6)]
  exact add_le_add left (mul_le_mul_of_nonneg_right t nn)

/-- At the unrestricted deletion order the last two populations follow
from the diagonal argument at scale x², where k = x¹⁶. -/
theorem upper_bands (hC : 0 < C) :
    ∃ a b u v c : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧
      ∀ᶠ x : ℝ in atTop, ∀ {k n : ℕ} (P : Packing (Fin n) k k),
      (k : ℝ) = x ^ 16 → P.StrictlyCompressed → P.waste ≤ C * x ^ 6 →
      b / x ^ 4 < u / x ^ 2 ∧ c * x ^ 18 ≤ P.tiltBand (a / x ^ 4) (b / x ^ 4) ∧
        c * x ^ 12 ≤ P.tiltBand (u / x ^ 2) (v / x ^ 2) := by
  obtain ⟨A, hA, η, hη, H⟩ := necessary hC
  obtain ⟨a, b, u, v, c, X, ha, ab, hu, uv, hc, _, pair⟩ :=
    TiltScales.populations_at_scale hC (show 0 < 1 / (2 * A) by positivity) (2 * A)
  refine ⟨a, b, u, v, c, ha, ab, hu, uv, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * A / η),
    eventually_ge_atTop X] with x hx hηx hxX
  intro k n P side pack waste
  have xp := zero_lt_one.trans_le hx
  have hk : 1 ≤ (k : ℝ) := side.symm ▸ one_le_pow₀ hx (n := 16)
  have cut : 2 * A / x ^ 4 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hη).mp (hηx.trans (le_self_pow₀ hx (by decide : 4 ≠ 0)))]
  have e := H P hx (Nat.cast_pos.mp (zero_lt_one.trans_le hk)) pack waste (by positivity) cut
  have m : x ^ 10 * (1 / (2 * A)) ≤ P.smallAngleEnergy (2 * A / x ^ 4) := by
    replace e := side.symm.le.trans e
    rw [mul_add, div_div_eq_mul_div, ← mul_div_assoc, show A * (x ^ 12 * x ^ 4) / (2 * A) =
      x ^ 16 / 2 by field_simp] at e
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos xp 6)
    linarith only [e]
  have h := pair P (x ^ 2) hk (hxX.trans (le_self_pow₀ hx (by decide)))
    (by simpa only [← pow_mul] using waste)
    (by
      rw [← pow_mul, ← pow_mul]
      exact m.trans (le_add_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (by unfold integerDistance; positivity))))
  simpa only [← pow_mul] using h

/-- When k is much larger than x¹⁵ and the deletion count is at most x⁶,
the cutoff x⁻³ separates two further inclinations. -/
theorem separated :
    ∃ D > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ {k n : ℕ} (P : Packing (Fin n) k k),
      D * x ^ 15 < (k : ℝ) → P.StrictlyCompressed → P.waste ≤ x ^ 6 →
      (∃ i, 1 / x ^ 6 < (P.tile i).inclination ∧ (P.tile i).inclination ≤ 2 / x ^ 3) ∧
      ∃ j, 2 / x ^ 3 < (P.tile j).inclination := by
  obtain ⟨A, hA, η, hη, H⟩ := necessary (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨B, hB, K, _, δ, hd, bands⟩ := TiltScales.energy_bands
  obtain ⟨M, hM, ε, he, cap⟩ := BoundedTilt.exists_energy_bound
  refine ⟨A * (1 + (4 * B + 3 * M)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / η),
    eventually_ge_atTop (1 / δ), eventually_ge_atTop (2 / ε)] with x hx e₁ e₂ e₃
  intro k n P h pack waste
  have xp := zero_lt_one.trans_le hx
  have kp : 0 < (k : ℝ) := lt_trans (by positivity) h
  have hk := Nat.cast_pos.mp kp
  have kl : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have big := P.one_le_waste_of_strictlyCompressed hk pack
  have hw := zero_le_one.trans big
  have sq : P.waste ^ 2 ≤ x ^ 12 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hw waste 2
  have small {r z : ℝ} (hr : 0 < r) (hz : z / r ≤ x) : z / x ^ 3 ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hr).mp (hz.trans (le_self_pow₀ hx (by decide : 3 ≠ 0)))]
  have force : (4 * B + 3 * M) * x ^ 9 < P.smallAngleEnergy (1 / x ^ 3) := by
    have z := H P hx hk pack (by simpa using waste) (by positivity) (small hη e₁)
    rw [div_div_eq_mul_div, div_one] at z
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ A * x ^ 6 by positivity)
    linarith only [h, z]
  constructor
  · by_contra! missing
    have zero : P.tiltBand (1 / x ^ 6) (2 * (1 / x ^ 3)) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨a, b⟩ := (Finset.mem_filter.mp hi).2
      exact (missing i a).not_ge (by rw [← mul_one (2 : ℝ), mul_div_assoc]; exact b)
    have z := bands P kl big (by positivity) le_rfl le_rfl (small hd e₂)
      (show 0 < 1 / x ^ 6 by positivity)
    simp only [Packing.tiltBand_self, zero, Nat.cast_zero, zero_mul, mul_zero, add_zero] at z
    have lim : P.smallAngleEnergy (1 / x ^ 3) ≤ 4 * B * x ^ 9 := by
      apply z.trans
      calc
        _ ≤ B * (x ^ 6 / (1 / x ^ 3) + 1 / x ^ 3 * x ^ 12 + (1 / x ^ 3) ^ 2 * x ^ 12 +
              1 / x ^ 6 / (1 / x ^ 3) * x ^ 12) := by gcongr
        _ = B * (3 * x ^ 9 + x ^ 6) := by field_simp; ring
        _ ≤ _ := by
          linarith only [mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx (show 6 ≤ 9 by decide)) hB.le]
    linarith only [lim, force, show 0 ≤ M * x ^ 9 by positivity]
  · by_contra! missing
    have z := (P.smallAngleEnergy_le (1 / x ^ 3)).trans
      (cap P kl (by positivity) (small he e₃) missing)
    have lim : P.smallAngleEnergy (1 / x ^ 3) ≤ 3 * M * x ^ 9 := by
      apply z.trans
      calc
        _ ≤ M * (x ^ 6 + 2 / x ^ 3 * x ^ 12) := by gcongr
        _ = M * (x ^ 6 + 2 * x ^ 9) := by field_simp
        _ ≤ _ := by
          linarith only [mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx (show 6 ≤ 9 by decide)) hM.le]
    linarith only [lim, force, show 0 ≤ B * x ^ 9 by positivity]

end SquarePacking.WastedSpace.CompressionAngles
