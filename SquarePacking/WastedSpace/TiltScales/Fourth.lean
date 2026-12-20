module

public import SquarePacking.WastedSpace.TiltScales.Bands
public import SquarePacking.WastedSpace.TiltCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A large upper tail forces tiles at the square root of the threshold

Write x = s². If T(x) has order R²/s³, a fixed fraction of its
energy is visible below (ks)² for a constant k. Use that cutoff in
the diagonal estimate and separate the two transport scales.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace
namespace TiltScales

variable {L R s c : ℝ} {n : ℕ} (P : Packing (Fin n) L L)

private theorem energy_from_tail {k D : ℝ} (hs : 0 < s) (hk : 0 < k)
    (sep : 2 * D ≤ c * k ^ 3)
    (many : c * R ^ 2 ≤ P.tiltTail (s ^ 2) * s ^ 3)
    (few : P.tiltTail ((k * s) ^ 2) * (k * s) ^ 3 ≤ D * R ^ 2) :
    c / 2 * R ^ 2 * s ≤ P.smallAngleEnergy ((k * s) ^ 2) := by
  have high : P.tiltTail ((k * s) ^ 2) * (s ^ 2) ^ 2 ≤ c / 2 * R ^ 2 * s := by
    apply le_of_mul_le_mul_right _ (pow_pos hk 3)
    linarith only [mul_le_mul_of_nonneg_right few hs.le,
      mul_le_mul_of_nonneg_right sep (show 0 ≤ R ^ 2 * s by positivity)]
  linarith only [P.tiltTail_step (sq_nonneg s) ((k * s) ^ 2),
    mul_le_mul_of_nonneg_right many hs.le, high]

/-- The energy estimate for two bands assumes at least one unit of waste.
At small s this follows from the tail hypothesis alone. -/
private theorem waste_of_tail {B : ℝ} (hc : 0 < c) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 1 ≤ R) (size : 1 ≤ R * s ^ 3) (small : 2 * B * s ≤ c)
    (hb : 0 < B) (coarse : P.angularEnergy ≤ B * P.waste ^ 2)
    (he : 0 ≤ P.waste) (many : c * R ^ 2 ≤ P.tiltTail (s ^ 2) * s ^ 3) :
    1 ≤ P.waste := by
  have rs : 1 ≤ R * s := size.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hs.le hs' (by decide)) (zero_le_one.trans hr))
  have lower : c * R ^ 2 * s ≤ P.angularEnergy := by
    apply le_trans _ (P.tiltTail_le_energy (sq_nonneg s))
    linarith only [mul_le_mul_of_nonneg_right many hs.le]
  by_contra! h
  have upper := coarse.trans (mul_le_of_le_one_right hb.le (pow_le_one₀ he h.le))
  have q := mul_le_mul_of_nonneg_left (one_le_pow₀ rs (n := 2)) hc.le
  linarith only [q, hc, small, mul_le_mul_of_nonneg_right (lower.trans upper) hs.le]

private theorem error_budget {E k q V : ℝ} (hs : 0 < s) (he : 0 ≤ E) (waste : E ≤ R)
    (size : 1 ≤ R * s ^ 3) (hk : 0 < k) (hq : 0 < q) (hv : 0 < V)
    (width : 1 ≤ q * k ^ 2) (slow : V ^ 2 * s ≤ q) (fast : 2 * k ^ 2 ≤ q * V) :
    E / (k * s) ^ 2 + q * s * E ^ 2 + (V * s) ^ 2 * E ^ 2 +
      2 * (k * s) ^ 2 / (V * s) * E ^ 2 ≤ 4 * (q * R ^ 2 * s) := by
  have hr := he.trans waste
  have sq := pow_le_pow_left₀ he waste 2
  have i : E / (k * s) ^ 2 ≤ q * R ^ 2 * s := by
    rw [div_le_iff₀ (by positivity)]
    have h := one_le_mul_of_one_le_of_one_le width size
    linarith only [waste, mul_le_mul_of_nonneg_left h hr]
  have j : (V * s) ^ 2 * E ^ 2 ≤ q * R ^ 2 * s := by
    linarith only [mul_le_mul_of_nonneg_right slow (show 0 ≤ s * R ^ 2 by positivity),
      mul_le_mul_of_nonneg_left sq (sq_nonneg (V * s))]
  have l : 2 * (k * s) ^ 2 / (V * s) * E ^ 2 ≤ q * R ^ 2 * s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right fast (show 0 ≤ s ^ 2 * R ^ 2 by positivity),
      mul_le_mul_of_nonneg_left sq (sq_nonneg (k * s))]
  linarith only [i, j, l, mul_le_mul_of_nonneg_left sq (mul_pos hq hs).le]

private theorem extract_count {E A k q V K N : ℝ}
    (hs : 0 < s) (hr : 0 < R) (waste : E ≤ R) (nn : 0 ≤ N) (hA : 0 < A)
    (hk : 0 < k) (hv : 0 < V) (hK : 0 < K)
    (budget : E / (k * s) ^ 2 + q * s * E ^ 2 + (V * s) ^ 2 * E ^ 2 +
      2 * (k * s) ^ 2 / (V * s) * E ^ 2 ≤ 4 * (q * R ^ 2 * s))
    (bound : 5 * A * q * R ^ 2 * s ≤ A *
      (E / (k * s) ^ 2 + q * s * E ^ 2 + (V * s) ^ 2 * E ^ 2 +
        2 * (k * s) ^ 2 / (V * s) * E ^ 2 + 2 * (k * s) ^ 2 * E * (N * (K * (V * s)) ^ 2))) :
    q / (2 * k ^ 2 * (K * V) ^ 2) * R ≤ N * s ^ 3 := by
  have pay : q * R ^ 2 * s ≤ 2 * (k * s) ^ 2 * E * (N * (K * (V * s)) ^ 2) := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [bound, mul_le_mul_of_nonneg_left budget hA.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos hr hs)
  linarith only [pay, mul_le_mul_of_nonneg_left waste
    (show 0 ≤ 2 * (k * s) ^ 2 * (N * (K * (V * s)) ^ 2) by positivity)]

/-- First use R itself as the waste bound. The threshold and the
width of the forced band are independent of R and of the side. -/
theorem sqrt_band {c : ℝ} (hc : 0 < c) :
    ∃ a b d δ : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ 0 < δ ∧
      ∀ {L R s : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → 1 ≤ R → P.waste ≤ R → 0 < s → s ≤ δ → 1 ≤ R * s ^ 3 →
      c * R ^ 2 ≤ P.tiltTail (s ^ 2) * s ^ 3 →
      d * R ≤ P.tiltBand (a * s) (b * s) * s ^ 3 := by
  obtain ⟨D, hD, tail⟩ := tiltTail_bound
  obtain ⟨B, hB, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨A, hA, K, hK, η, hη, bands⟩ := energy_bands
  let q := c / (10 * A)
  have hq : 0 < q := by unfold q; positivity
  have scale : 5 * A * q = c / 2 := by unfold q; field_simp; norm_num
  let k := max 1 (max (2 * D / c) (1 / q))
  have one : 1 ≤ k := le_max_left ..
  have hk := zero_lt_one.trans_le one
  have sep : 2 * D ≤ c * k ^ 3 := by
    have h : 2 * D / c ≤ k := (le_max_left ..).trans (le_max_right ..)
    linarith only [(div_le_iff₀ hc).mp (h.trans (le_self_pow₀ one (by decide : 3 ≠ 0)))]
  have width : 1 ≤ q * k ^ 2 := by
    have h : 1 / q ≤ k := (le_max_right ..).trans (le_max_right ..)
    linarith only [(div_le_iff₀ hq).mp (h.trans (le_self_pow₀ one (by decide : 2 ≠ 0)))]
  let V := q + 2 * k ^ 2 / q
  have fast : 2 * k ^ 2 ≤ q * V := by
    have h : 2 * k ^ 2 / q ≤ V := le_add_of_nonneg_left hq.le
    linarith only [(div_le_iff₀ hq).mp h]
  have qv : q < V := lt_add_of_pos_right _ (by positivity)
  have hv := hq.trans qv
  let δ := min (min 1 (c / (2 * B))) (min (q / k ^ 2) (min (η / V) (q / V ^ 2)))
  refine ⟨K * q, K * V, q / (2 * k ^ 2 * (K * V) ^ 2), δ, mul_pos hK hq,
    mul_lt_mul_of_pos_left qv hK, by positivity, by unfold δ; positivity, ?_⟩
  intro L R s n P hl hr waste hs small size many
  obtain ⟨left, right⟩ := le_min_iff.mp small
  obtain ⟨unit, tiny⟩ := le_min_iff.mp left
  obtain ⟨cut, right⟩ := le_min_iff.mp right
  obtain ⟨cap, slow⟩ := le_min_iff.mp right
  have lp := zero_lt_one.trans_le hl
  have rp := zero_lt_one.trans_le hr
  have he := P.waste_nonneg lp.le lp.le
  have tiny' : 2 * B * s ≤ c := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * B)).mp tiny]
  have hE := waste_of_tail P hc hs unit hr size tiny' hB (coarse _ P lp.le lp.le) he many
  have sk : s ≤ k * s := le_mul_of_one_le_left hs.le one
  have high := tail lp lp P hr waste (mul_pos hk hs)
    (size.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le sk 3) rp.le))
  have low := energy_from_tail P hs hk sep many high
  have order : (k * s) ^ 2 ≤ q * s := by
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos hk)).mp cut) hs.le]
  have h := low.trans (bands P hl hE (by positivity) order
    (mul_le_mul_of_nonneg_right qv.le hs.le)
    (by linarith only [(le_div_iff₀ hv).mp cap]) (show 0 < 2 * (k * s) ^ 2 by positivity))
  simp only [Packing.tiltBand_self, Nat.cast_zero, zero_mul, add_zero] at h
  have err := error_budget hs he waste size hk hq hv width
    (by linarith only [(le_div_iff₀ (sq_pos_of_pos hv)).mp slow]) fast
  rw [mul_assoc K q s, mul_assoc K V s]
  apply extract_count hs rp waste (Nat.cast_nonneg _) hA hk hv hK err
  rwa [scale]

end TiltScales

/-- Proposition 11 of *Tilt scales and one extra square*. For every
sufficiently small x in the tail range, attaining the upper order of
T(x) forces at least d R / x^(3/2) tiles at inclination of order √x.
The threshold on x is uniform over packings and side lengths. -/
theorem fourth_tilt_scale {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ a b d δ : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ 0 < δ ∧
      ∀ {L x : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let R := L ^ (3 / 5 : ℝ)
      1 ≤ L → P.waste ≤ C * R → L ^ (-2 / 5 : ℝ) ≤ x → x ≤ δ →
      c * R ^ 2 ≤ P.tiltTail x * x ^ (3 / 2 : ℝ) →
      x < a * Real.sqrt x ∧
        d * R ≤ P.tiltBand (a * Real.sqrt x) (b * Real.sqrt x) * x ^ (3 / 2 : ℝ) := by
  let D := max 1 C
  have one : 1 ≤ D := le_max_left ..
  have hp : 0 < D := hC.trans_le (le_max_right ..)
  obtain ⟨a, b, d, u, ha, hab, hd, hu, force⟩ :=
    TiltScales.sqrt_band (show 0 < c / D ^ 2 by positivity)
  refine ⟨a, b, d * D, (min u (a / 2)) ^ 2, ha, hab, by positivity, by positivity, ?_⟩
  intro L x n P R hl waste lo hi many
  have lp := zero_lt_one.trans_le hl
  have hr : 1 ≤ R := Real.one_le_rpow hl (by norm_num)
  have xp : 0 < x := (Real.rpow_pos_of_pos lp _).trans_le lo
  have hs := Real.sqrt_pos.mpr xp
  have top : Real.sqrt x ≤ min u (a / 2) := by
    simpa only [Real.sqrt_sq (show 0 ≤ min u (a / 2) by positivity)] using
      Real.sqrt_le_sqrt hi
  have pow : (Real.sqrt x) ^ 3 = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast xp.le]
    norm_num
  have size : 1 ≤ R * (Real.sqrt x) ^ 3 := by
    rw [pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ L ^ (-2 / 5 : ℝ)) lo
        (by norm_num : (0 : ℝ) ≤ 3 / 2)) (zero_le_one.trans hr))
    unfold R
    rw [← Real.rpow_mul lp.le, ← Real.rpow_add lp]
    norm_num
  have lower : c / D ^ 2 * (D * R) ^ 2 ≤
      P.tiltTail ((Real.sqrt x) ^ 2) * (Real.sqrt x) ^ 3 := by
    rw [Real.sq_sqrt xp.le, pow, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact many
  have hw := waste.trans (mul_le_mul_of_nonneg_right
    (show C ≤ D from le_max_right ..) (zero_le_one.trans hr))
  have high := force P hl (one_le_mul_of_one_le_of_one_le one hr) hw hs
    (le_min_iff.mp top).1 (size.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hr) one) (by positivity))) lower
  rw [pow, ← mul_assoc] at high
  refine ⟨?_, high⟩
  have lt : Real.sqrt x < a := by linarith [(le_min_iff.mp top).2]
  simpa only [← sq, Real.sq_sqrt xp.le] using mul_lt_mul_of_pos_right lt hs

end SquarePacking.WastedSpace
