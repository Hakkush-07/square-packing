module

public import SquarePacking.WastedSpace.NonintegerOptima.Optimal
public import SquarePacking.WastedSpace.TiltScales.Near
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting exceptions above the lower integer grid -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open CompressionAngles

private theorem low_tiles {a C : ℝ} (ha : 0 < a) (hc : 1 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      L = x ^ 5 → P.waste ≤ C * x ^ 3 →
      x ^ 10 / 2 ≤ (P.tiltBand (-1) (a / x ^ 2) : ℝ) := by
  obtain ⟨D, hD, tail⟩ := tiltTail_bound
  let z := Real.sqrt a
  have zp := Real.sqrt_pos.mpr ha
  change 0 < z at zp
  let B := max C (1 / z ^ 3)
  have hb : 1 ≤ B := hc.trans (le_max_left ..)
  let K := D * B ^ 2 / z ^ 3
  have cp := zero_lt_one.trans_le hc
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * (C + K))] with x hx huge
  intro L n P eq waste
  have xp := zero_lt_one.trans_le hx
  have lp : 0 < L := eq.symm ▸ pow_pos xp 5
  have t := tail lp lp P (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hx (n := 3)))
    (waste.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_pos xp 3).le))
    (div_pos zp xp) (by
      rw [show B * x ^ 3 * (z / x) ^ 3 = B * z ^ 3 by field_simp]
      exact (div_le_iff₀ (pow_pos zp 3)).mp (le_max_right ..))
  rw [div_pow z x 2, show z ^ 2 = a from Real.sq_sqrt ha.le] at t
  have cost : (P.tiltTail (a / x ^ 2) : ℝ) ≤ K * x ^ 9 := by
    apply le_of_mul_le_mul_right _ (pow_pos (div_pos zp xp) 3)
    apply t.trans_eq
    unfold K
    field_simp
  have cover : n ≤ P.tiltBand (-1) (a / x ^ 2) + P.tiltTail (a / x ^ 2) := by
    unfold Packing.tiltBand Packing.tiltTail
    conv_lhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    exact le_trans (Finset.card_le_card (by
      intro i hi
      rcases le_total (P.tile i).inclination (a / x ^ 2) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hi, by linarith [(P.tile i).inclination_nonneg], h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)))
      (Finset.card_union_le ..)
  rw [Packing.waste, Fintype.card_fin, eq] at waste
  have count := (Nat.cast_le (α := ℝ)).mpr cover
  rw [Nat.cast_add] at count
  linarith only [count, cost, waste, mul_le_mul_of_nonneg_right huge (pow_pos xp 9).le,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (show 3 ≤ 9 by decide)) cp.le]

/-- Above the floor, the two forced bands and the nearly upright tiles
give an even larger exceptional set of order at least L^(6/5). -/
theorem above {C : ℝ} (hc : 1 ≤ C) :
    ∃ d > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {m n : ℕ} {u : ℝ} (P : Packing (Fin n) L L),
      L = m + u → 1 ≤ m → m ^ 2 < n → 0 < u → u ≤ 1 / 2 →
      P.waste ≤ C * (L ^ (1 / 5 : ℝ)) ^ 3 → ∀ S : Finset ℝ, S.card ≤ 2 →
      d * (L ^ (1 / 5 : ℝ)) ^ 6 ≤ (outside P S : ℝ) := by
  obtain ⟨a, b, u, v, c, X, ha, _, _, _, cp, _, bands⟩ :=
    uniform_tilt_populations_above_grid (zero_lt_one.trans_le hc)
  let d := min (1 / 2 : ℝ) c
  have dp : 0 < d := by unfold d; positivity
  have grow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)
  refine ⟨d, dp, ?_⟩
  filter_upwards [grow.eventually (low_tiles ha hc), grow.eventually_ge_atTop X,
    grow.eventually_ge_atTop 1, eventually_ge_atTop 1] with L low large hx hl
  rintro m n r P rfl hm many hr half waste S two
  let x := ((m : ℝ) + r) ^ (1 / 5 : ℝ)
  change 1 ≤ x at hx
  have xp := zero_lt_one.trans_le hx
  have eq : (m : ℝ) + r = x ^ 5 := by
    unfold x
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hl)]
    norm_num
  obtain ⟨sep, mid, high⟩ := bands hm many hr half P large waste
  by_contra! few
  change (outside P S : ℝ) < d * x ^ 6 at few
  have small : (outside P S : ℝ) < x ^ 10 / 2 := by
    rw [div_eq_inv_mul]
    exact few.trans_le (mul_le_mul (by norm_num; exact min_le_left ..)
      (pow_le_pow_right₀ hx (by decide)) (by positivity) (by positivity))
  have z : (outside P S : ℝ) < c * x ^ 9 := few.trans_le
    (mul_le_mul (min_le_right ..) (pow_le_pow_right₀ hx (by decide)) (by positivity) cp.le)
  have w : (outside P S : ℝ) < c * x ^ 6 := few.trans_le
    (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
  obtain ⟨i, hi, _, ir⟩ := hit (small.trans_le (low P eq waste))
  obtain ⟨j, hj, jl, jr⟩ := hit (z.trans_le mid)
  obtain ⟨l, h, ll, _⟩ := hit (w.trans_le high)
  exact (by decide : ¬3 ≤ (2 : ℕ))
    ((three hi hj h (ir.trans_lt jl) ((jr.trans_lt sep).trans ll)).trans two)

end SquarePacking.WastedSpace.NonintegerOptima
