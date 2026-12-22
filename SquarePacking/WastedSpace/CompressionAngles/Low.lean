module

public import SquarePacking.WastedSpace.CompressionAngles.Chords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The populations near upright and along the long stacks -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.CompressionAngles

variable {k n : ℕ} {x C : ℝ}

/-- With deletion allowance C x⁶, the energy up to x⁻⁴ and the cost of
the defective part of any section are both O(x¹⁰). -/
private theorem estimates (hC : 0 < C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ {k n : ℕ} (P : Packing (Fin n) k k),
      0 < k → P.StrictlyCompressed → P.waste ≤ C * x ^ 6 →
      P.smallAngleEnergy (1 / x ^ 4) ≤ A * x ^ 10 ∧
      P.waste + 257 * P.angularEnergy ≤ A * x ^ 12 ∧
      ∀ a b : ℝ, 0 ≤ a → 0 < b →
        (k : ℝ) / 2 ≤ A * x ^ 12 + 2 * (a * k * (A * x ^ 10) + P.tiltBand a b * b) +
          A * x ^ 6 / b := by
  obtain ⟨D, K, δ, hD, hK, hd, H⟩ := selected
  obtain ⟨B, hB, η, he, energy⟩ := exists_diagonal_energy_bound
  obtain ⟨M, hM, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  let T := B * (1 + C + C ^ 2)
  let A := 1 + T + C + 257 * M * C ^ 2 + D * (K * C + T) + D * C
  have ht : 0 < T := by unfold T; positivity
  refine ⟨A, by unfold A; linarith only
    [show 0 ≤ T + C + 257 * M * C ^ 2 + D * (K * C + T) + D * C by positivity], ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / η),
    eventually_ge_atTop (1 / (K * δ))] with x hx xη xd
  intro k n P hk hc cost
  have xp := zero_lt_one.trans_le hx
  have kp : 0 < (k : ℝ) := by positivity
  have hw := P.waste_nonneg kp.le kp.le
  have pow := pow_le_pow_left₀ hw cost 2
  have cut : 1 / x ^ 2 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_le_iff₀ he).mp xη, mul_le_mul_of_nonneg_left (le_self_pow₀ hx
      (by decide : 2 ≠ 0)) he.le]
  have diag := energy kp kp P (by positivity) cut
  rw [show ((1 : ℝ) / x ^ 2) ^ 2 = 1 / x ^ 4 by ring] at diag
  have low : P.smallAngleEnergy (1 / x ^ 4) ≤ T * x ^ 10 := by
    apply diag.trans
    rw [div_div_eq_mul_div, div_one, one_div, inv_mul_eq_div]
    have e : P.waste ^ 2 / x ^ 2 ≤ C ^ 2 * x ^ 10 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow]
    unfold T
    rw [mul_assoc B]
    apply mul_le_mul_of_nonneg_left _ hB.le
    linarith only [e, one_le_pow₀ hx (n := 10), mul_le_mul_of_nonneg_right cost (sq_nonneg (x ^ 2))]
  have base : P.waste + 257 * P.angularEnergy ≤ A * x ^ 12 := by
    have q : C + 257 * M * C ^ 2 ≤ A := by
      unfold A
      linarith only [ht, show 0 ≤ D * (K * C + T) by positivity, show 0 ≤ D * C by positivity]
    have m := coarse (Fin n) P kp.le kp.le
    have pw := pow_le_pow_right₀ hx (show 6 ≤ 12 by decide)
    linarith only [cost, m, mul_le_mul_of_nonneg_left pw hC.le,
      mul_le_mul_of_nonneg_left pow hM.le,
      mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ x ^ 12)]
  have ta : T ≤ A := by
    unfold A
    linarith only [show 0 ≤ C + 257 * M * C ^ 2 + D * (K * C + T) + D * C by positivity]
  refine ⟨low.trans (by gcongr), base, ?_⟩
  intro a b ha hb
  have small : 1 / x ^ 4 / K ≤ δ := by
    rw [div_le_iff₀ hK, div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity : 0 < K * δ)).mp xd,
      mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : 4 ≠ 0))
        (show 0 ≤ K * δ by positivity)]
  have raw := H P hc ha hb (by positivity) small
  rw [mul_div_cancel₀ _ hK.ne', div_div_eq_mul_div, div_div_eq_mul_div, div_one] at raw
  have bd : D * (K * C + T) ≤ A := by
    unfold A
    linarith only [show 0 ≤ 1 + T + C + 257 * M * C ^ 2 + D * C by positivity]
  have dc : D * C ≤ A := by unfold A; exact le_add_of_nonneg_left (by positivity)
  have part : D * (P.waste * K * x ^ 4 + P.smallAngleEnergy (1 / x ^ 4)) ≤ A * x ^ 10 := by
    linarith only [mul_le_mul_of_nonneg_left low hD.le,
      mul_le_mul_of_nonneg_right cost (show 0 ≤ D * K * x ^ 4 by positivity),
      mul_le_mul_of_nonneg_right bd (show 0 ≤ x ^ 10 by positivity)]
  have last : D * P.waste ≤ A * x ^ 6 := by
    linarith only [mul_le_mul_of_nonneg_left cost hD.le,
      mul_le_mul_of_nonneg_right dc (show 0 ≤ x ^ 6 by positivity)]
  exact raw.trans (add_le_add (add_le_add base (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left part (by positivity)) le_rfl) (by norm_num)))
    (div_le_div_of_nonneg_right last hb.le))

private theorem first {A : ℝ} (hA : 1 ≤ A) (hx : 1 ≤ x)
    (size : (16 * A) ^ 2 * x ^ 15 ≤ (k : ℝ)) (P : Packing (Fin n) k k)
    (low : P.smallAngleEnergy (1 / x ^ 4) ≤ A * x ^ 10)
    (base : P.waste + 257 * P.angularEnergy ≤ A * x ^ 12) :
    (k : ℝ) ^ 2 / 2 ≤ P.tiltBand (-1) (16 * A * x ^ 5 / k) := by
  have xp := zero_lt_one.trans_le hx
  have ap := zero_lt_one.trans_le hA
  have kp : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) size
  have hw := P.waste_nonneg kp.le kp.le
  have ha : 0 ≤ P.angularEnergy := (P.smallAngleEnergy_nonneg 0).trans (P.smallAngleEnergy_le 0)
  have large : 16 * A * x ^ 20 ≤ (k : ℝ) ^ 2 := calc
    _ ≤ ((16 * A) ^ 2 * x ^ 15) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ (by linarith : 1 ≤ 16 * A) (by decide))
        (pow_le_pow_right₀ hx (by decide)) (by positivity) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) size 2
  have big : A * x ^ 12 ≤ (k : ℝ) ^ 2 / 16 := by
    linarith only [large, mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (show 12 ≤ 20 by decide)) ap.le]
  have few : (P.tiltTail (1 / x ^ 4) : ℝ) ≤ (k : ℝ) ^ 2 / 16 := by
    have h := (P.tiltTail_le_energy (x := 1 / x ^ 4) (by positivity)).trans
      (show P.angularEnergy ≤ A * x ^ 12 by linarith only [ha, hw, base])
    rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
    linarith only [large, h]
  let a := 16 * A * x ^ 5 / k
  have pa : 0 < a := by unfold a; positivity
  have pay : A * x ^ 10 ≤ (k : ℝ) ^ 2 / 16 * a ^ 2 := by
    unfold a
    rw [div_pow]
    field_simp
    nlinarith
  have many : (P.tiltTail a : ℝ) ≤ (k : ℝ) ^ 2 / 8 := by
    apply le_of_mul_le_mul_right _ (pow_pos pa 2)
    linarith only [P.tiltTail_step pa.le (1 / x ^ 4), low, pay,
      mul_le_mul_of_nonneg_right few (sq_nonneg a)]
  have cover : n ≤ P.tiltBand (-1) a + P.tiltTail a := by
    unfold Packing.tiltBand Packing.tiltTail
    conv_lhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    exact le_trans (Finset.card_le_card (by
      intro i _
      rcases le_total (P.tile i).inclination a with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by linarith [(P.tile i).inclination_nonneg], h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      (Finset.card_union_le ..)
  have enough : P.waste ≤ (k : ℝ) ^ 2 / 16 := by linarith only [ha, base, big]
  rw [Packing.waste, Fintype.card_fin] at enough
  change _ ≤ (P.tiltBand (-1) a : ℝ)
  linarith only [enough, many,
    show (n : ℝ) ≤ P.tiltBand (-1) a + (P.tiltTail a : ℝ) by exact_mod_cast cover,
    sq_nonneg (k : ℝ)]

/-- Use x = k^(1/16) at the optimal deletion order. Taking x a small
multiple of k^(1/15) instead gives the three-inclination obstruction. -/
theorem low_bands (hC : 0 < C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop, ∀ {k n : ℕ} (P : Packing (Fin n) k k),
      B ^ 2 * x ^ 15 < (k : ℝ) → P.StrictlyCompressed → P.waste ≤ C * x ^ 6 →
      B * x ^ 5 / k < 1 / (B * x ^ 10) ∧
      (k : ℝ) ^ 2 / 2 ≤ P.tiltBand (-1) (B * x ^ 5 / k) ∧
      (k : ℝ) ^ 2 ≤ 16 * B * x ^ 6 * P.tiltBand (1 / (B * x ^ 10)) (B * x ^ 6 / k) := by
  obtain ⟨A, hA, ready⟩ := estimates hC
  let B := 16 * A
  have hb : 1 ≤ B := by unfold B; linarith
  have bp := zero_lt_one.trans_le hb
  refine ⟨B, hb, ?_⟩
  filter_upwards [ready, eventually_ge_atTop 1] with x get hx
  intro k n P size pack waste
  have xp := zero_lt_one.trans_le hx
  have kp : 0 < (k : ℝ) := lt_trans (by positivity) size
  obtain ⟨low, base, test⟩ := get P (Nat.cast_pos.mp kp) pack waste
  refine ⟨?_, first hA hx size.le P low base, ?_⟩
  · rw [div_lt_div_iff₀ kp (by positivity)]
    linarith only [size]
  have pay : A * x ^ 12 ≤ (k : ℝ) / 16 := by
    have h : B * x ^ 12 ≤ B ^ 2 * x ^ 15 :=
      mul_le_mul (le_self_pow₀ hb (by decide)) (pow_le_pow_right₀ hx (by decide))
        (by positivity) (by positivity)
    have hz := h.trans size.le
    unfold B at hz
    linarith only [hz]
  have small : 1 / (B * x ^ 10) * k * (A * x ^ 10) = (k : ℝ) / 16 := by
    have ap := zero_lt_one.trans_le hA
    unfold B
    field_simp
  have large : A * x ^ 6 / (B * x ^ 6 / k) = (k : ℝ) / 16 := by
    have ap := zero_lt_one.trans_le hA
    unfold B
    field_simp
  have z := test (1 / (B * x ^ 10)) (B * x ^ 6 / k) (by positivity) (by positivity)
  rw [small, large] at z
  have q : (k : ℝ) ≤ 16 *
      ((P.tiltBand (1 / (B * x ^ 10)) (B * x ^ 6 / k) : ℝ) * (B * x ^ 6 / k)) := by
    linarith only [pay, z, kp]
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ kp] at q
  linarith only [q]

end SquarePacking.WastedSpace.CompressionAngles
