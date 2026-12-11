module

public import SquarePacking.CubePacking.Asymptotics.Shell
public import SquarePacking.HypercubePacking.Plane
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Summing the cubic shell recurrence

The loss from each face is planar. A planar upper bound with exponent a gives a cubic
upper bound with exponent 1+a, both for real sides and for strict deletion counts. -/

@[expose] public section
noncomputable section

open Filter Asymptotics

namespace SquarePacking.HypercubePacking

private theorem iterate_steps (u : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (h : ∀ j < n, u (j + 1) ≤ u j + b) : u n ≤ u 0 + n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := h n (by omega)
    push_cast
    linarith

private theorem steps_le_power {u : ℕ → ℝ} {n : ℕ} {a x A B : ℝ} (hx : 1 ≤ x)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : (n : ℝ) ≤ x) (h₀ : u 0 ≤ B)
    (hs : ∀ j < n, u (j + 1) ≤ u j + A * x ^ a) : u n ≤ (B + A) * x ^ (1 + a) := by
  have hx₀ : 0 < x := by linarith
  have hx₁ := Real.one_le_rpow hx ha
  have hprod : 1 ≤ x * x ^ a := one_le_mul_of_one_le_of_one_le hx hx₁
  calc
    u n ≤ u 0 + n * (A * x ^ a) := iterate_steps u n _ hs
    _ ≤ B * (x * x ^ a) + x * (A * x ^ a) := add_le_add
      (h₀.trans (le_mul_of_one_le_right hB hprod))
      (mul_le_mul_of_nonneg_right hn (mul_nonneg hA (zero_le_one.trans hx₁)))
    _ = (B + A) * x ^ (1 + a) := by rw [Real.rpow_add hx₀, Real.rpow_one]; ring

/-- A planar waste estimate at infinity gives the cubic upper estimate at all large real
sides, uniformly over their fractional parts. -/
theorem minimumWaste_three_isBigO_of_planar {a : ℝ} (ha : 0 ≤ a)
    (hp : SquarePacking.minimumWaste =O[atTop] (fun x : ℝ => x ^ a)) :
    minimumWaste 3 =O[atTop] (fun x : ℝ => x ^ (1 + a)) := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp hp
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  let t := max 1 T
  have ht : 1 ≤ t := le_max_left ..
  have ht' : T ≤ t := le_max_right ..
  let B := (t + 1) ^ 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply IsBigO.of_bound (B + (3 * C + 3))
  filter_upwards [eventually_ge_atTop t] with x hx
  have hx₁ := ht.trans hx
  have hx₀ : 0 ≤ x := by linarith
  let n := ⌊x - t⌋₊
  let r := x - (n : ℝ)
  have hf : (n : ℝ) ≤ x - t := Nat.floor_le (sub_nonneg.mpr hx)
  have hf' : x - t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : t ≤ r := by dsimp [r]; linarith
  have hr' : r ≤ t + 1 := by dsimp [r]; linarith
  have hr₀ : 0 ≤ r := by linarith
  have hrn : r + n = x := sub_add_cancel ..
  have hb : minimumWaste 3 r ≤ B := by
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    exact pow_le_pow_left₀ hr₀ hr' _
  have hbound := steps_le_power (u := fun j : ℕ => minimumWaste 3 (r + j))
    (n := n) hx₁ ha (A := 3 * C + 3) (by positivity) hB (by linarith)
    (by simpa using hb) (by
      intro j hj
      let y := r + (j : ℝ)
      have hy : t ≤ y := by exact hr.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
      have hy₀ : 0 ≤ y := by linarith
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
      have hyx : y ≤ x := by dsimp [y]; linarith
      have hp' := hT y (ht'.trans hy)
      change ‖SquarePacking.minimumWaste y‖ ≤ C * ‖y ^ a‖ at hp'
      rw [← minimumWaste_two y hy₀, Real.norm_eq_abs, abs_of_nonneg (minimumWaste_nonneg hy₀),
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy₀ _)] at hp'
      have hw := hp'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₀ hyx ha) hC.le)
      have hfrac := Nat.lt_floor_add_one y
      have hstep := minimumWaste_three_shell hy₀
      have hpow := Real.one_le_rpow hx₁ ha
      change minimumWaste 3 (r + ((j + 1 : ℕ) : ℝ)) ≤ minimumWaste 3 y + _
      rw [Nat.cast_add_one, ← add_assoc]
      change minimumWaste 3 (y + 1) ≤ _
      linarith)
  simpa only [hrn, Real.norm_eq_abs, abs_of_nonneg (minimumWaste_nonneg hx₀),
    abs_of_nonneg (Real.rpow_nonneg hx₀ _)] using hbound

/-- Cubic deficiency inherits a planar upper exponent with one extra power of k. -/
theorem cStar_three_isBigO_of_planar {a : ℝ} (ha : 0 ≤ a)
    (hp : (fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ a)) :
    (fun k : ℕ => (cStar 3 k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (1 + a)) := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp hp
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  let t := max 1 T
  have ht : 1 ≤ t := le_max_left ..
  have ht' : T ≤ t := le_max_right ..
  let B : ℝ := packingDeficiency 3 t
  apply IsBigO.of_bound (B + (3 * C + 6))
  filter_upwards [eventually_ge_atTop t] with k hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast ht.trans hk
  have hkn : t + (k - t) = k := by omega
  have hb := steps_le_power (u := fun j : ℕ => (packingDeficiency 3 (t + j) : ℝ))
    (n := k - t) hk₁ ha (A := 3 * C + 6) (by positivity) (B := B) (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.sub_le k t) (by simp [B]) (by
      intro j hj
      let l := t + j
      have hl : 0 < l := by dsimp [l]; omega
      have htl : T ≤ l := by dsimp [l]; omega
      have hlk : (l : ℝ) ≤ k := by exact_mod_cast (show l ≤ k by dsimp [l]; omega)
      have hp' := hT l htl
      change ‖(SquarePacking.cStar l : ℝ)‖ ≤ C * ‖(l : ℝ) ^ a‖ at hp'
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hp'
      have hp'' := hp'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Nat.cast_nonneg _) hlk ha) hC.le)
      have step := packingDeficiency_three_shell hl
      rw [packingDeficiency_eq_cStar_add_one (d := 2) hl, cStar_two hl] at step
      have hs : (packingDeficiency 3 (l + 1) : ℝ) ≤ packingDeficiency 3 l +
          3 * ((SquarePacking.cStar l : ℝ) + 1) + 3 := by exact_mod_cast step
      have hpow := Real.one_le_rpow hk₁ ha
      change (packingDeficiency 3 (t + (j + 1)) : ℝ) ≤ (packingDeficiency 3 l : ℝ) + _
      rw [← Nat.add_assoc]
      change (packingDeficiency 3 (l + 1) : ℝ) ≤ _
      linarith)
  rw [hkn, packingDeficiency_eq_cStar_add_one (d := 3) (by omega : 0 < k),
    Nat.cast_add_one] at hb
  change ‖(cStar 3 k : ℝ)‖ ≤ _ * ‖(k : ℝ) ^ (1 + a)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  linarith

/-- The Bui--McClenagan planar exponent in the shell estimate. -/
theorem minimumWaste_three_eight_fifths_of_planar
    (hp : SquarePacking.minimumWaste =O[atTop] (fun x : ℝ => x ^ (3 / 5 : ℝ))) :
    minimumWaste 3 =O[atTop] (fun x : ℝ => x ^ (8 / 5 : ℝ)) := by
  convert minimumWaste_three_isBigO_of_planar (by norm_num : (0 : ℝ) ≤ 3 / 5) hp using 1
  norm_num

/-- The cubic upper bound from Ryu's planar three-eighths exponent. -/
theorem cStar_three_eleven_eighths_of_planar
    (hp : (fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) ^ (3 / 8 : ℝ))) :
    (fun k : ℕ => (cStar 3 k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (11 / 8 : ℝ)) := by
  convert cStar_three_isBigO_of_planar (by norm_num : (0 : ℝ) ≤ 3 / 8) hp using 1
  norm_num

/-- The alternative cubic upper bound from the planar two-fifths exponent. -/
theorem cStar_three_seven_fifths_of_planar
    (hp : (fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ))) :
    (fun k : ℕ => (cStar 3 k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (7 / 5 : ℝ)) := by
  convert cStar_three_isBigO_of_planar (by norm_num : (0 : ℝ) ≤ 2 / 5) hp using 1
  norm_num

end SquarePacking.HypercubePacking
