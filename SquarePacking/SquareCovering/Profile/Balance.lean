module

public import SquarePacking.SquareCovering.Profile.Phase
public import SquarePacking.SquareCovering.Rigidity.TransportBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balancing the fixed-grid estimate with the band sum -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {n : ℕ} {t : Fin n → UnitSquare} {L B T H K u : ℝ}

/-- The nonlinear cost when the excess is bounded by B cubed. -/
def price (B L : ℝ) := min (B ^ 11 / L) (B ^ 6 * √(B ^ 3 / L))

theorem price_nonneg (hb : 0 ≤ B) (hl : 0 ≤ L) : 0 ≤ price B L :=
  le_min (by positivity) (by positivity)

private theorem compare (hl : 0 < L) (hb : 0 < B) :
    (B ^ 6 * √(B ^ 3 / L)) ^ 2 * L ^ 2 = B ^ 15 * L ∧
    (B ^ 11 / L) ^ 2 * L ^ 2 = B ^ 15 * B ^ 7 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  constructor <;> field_simp

theorem price_outer (hl : 0 < L) (hb : 0 < B) (side : L ≤ B ^ 7) :
    price B L = B ^ 6 * √(B ^ 3 / L) := by
  apply min_eq_right
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  rw [(compare hl hb).1, (compare hl hb).2]
  exact mul_le_mul_of_nonneg_left side (by positivity)

theorem price_inner (hl : 0 < L) (hb : 0 < B) (side : B ^ 7 ≤ L) :
    price B L = B ^ 11 / L := by
  apply min_eq_left
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  rw [(compare hl hb).1, (compare hl hb).2]
  exact mul_le_mul_of_nonneg_left side (by positivity)

theorem price_low (hl : 0 < L) (hb : 1 ≤ B) (side : B ^ 5 ≤ L) :
    B ^ 6 * (B ^ 3 / L) ≤ price B L := by
  have b := zero_lt_one.trans_le hb
  have v : B ^ 3 / L ≤ 1 := (div_le_one hl).mpr
    ((pow_le_pow_right₀ hb (by decide : 3 ≤ 5)).trans side)
  refine le_min ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      linarith only [pow_le_pow_right₀ hb (by decide : 9 ≤ 11)]) hl.le
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact pow_le_of_le_one (by positivity) v (by decide)

private theorem outer (est : BandEstimate K u) (hk : 0 < K) (hl : 1 ≤ L)
    (c : Covers t (rect L L)) (hb : 1 ≤ B) (he : (n : ℝ) - L ^ 2 ≤ B ^ 3)
    (scale : 1 / B ^ 2 ≤ u) (hh : 1 ≤ H) (side : H * B ^ 5 ≤ L) (lo : L ≤ B ^ 7) :
    energy t L (H * (B ^ 3 / L)) ≤ (1 + 12 * K * √H) * price B L := by
  have l := zero_lt_one.trans_le hl
  have b := zero_lt_one.trans_le hb
  have p := zero_lt_one.trans_le hh
  have z : B ^ 4 ≤ price B L := by
    rw [price_outer l b lo]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    apply le_of_mul_le_mul_right _ (pow_pos l 2)
    rw [(compare l b).1]
    linarith only [mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ B ^ 8 * L)]
  have top : H * (B ^ 3 / L) * B ^ 2 ≤ 1 := by field_simp; linarith only [side]
  have e := est.small_energy hk hl c hb he
    (lo.trans (pow_le_pow_right₀ hb (by decide))) scale (by positivity) top
  rw [Real.sqrt_mul p.le] at e
  rw [price_outer l b lo] at z ⊢
  linarith only [z, e]

private theorem centers (est : BandEstimate K u) (hk : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L B : ℝ},
      1 ≤ L → Covers t (rect L L) → 1 ≤ B → (n : ℝ) - L ^ 2 ≤ B ^ 3 →
      1 / B ^ 2 ≤ u → L ≤ B ^ 8 → ∑ i, defect (t i) ≤ C * L * B ^ 5 := by
  obtain ⟨C, hc, phase⟩ := phase_bound
  refine ⟨C * (5 + 12 * K), by positivity, fun {n t L B} hl c hb he sc side => ?_⟩
  have l := zero_lt_one.trans_le hl
  have b := zero_lt_one.trans_le hb
  let s := 1 / B ^ 2 / 4
  have p : 0 < s := by unfold s; positivity
  have sm : s ≤ 1 := by
    have r : 1 / B ^ 2 ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hb) |>.trans
      (by norm_num)
    unfold s
    linarith
  have v := phase hl c (one_le_pow₀ hb) he p sm
  have k := est.small_energy hk hl c hb he side sc (u := 1 / B ^ 2)
    (by positivity) (by rw [div_mul_cancel₀ _ (by positivity)])
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq b.le] at k
  rw [show 4 * s = 1 / B ^ 2 by unfold s; ring, show B ^ 3 / s = 4 * B ^ 5 by
    unfold s; field_simp] at v
  rw [show 4 * (K * 3) * B ^ 6 * (1 / B) = 12 * K * B ^ 5 by field_simp; ring] at k
  linarith only [v, mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ C * L),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 4 ≤ 5))
      (by positivity : 0 ≤ C * L)]

private theorem enlarge (hl : 0 < L) (hb : 0 < B) :
    ∃ T, B ≤ T ∧ L ≤ T ^ 8 ∧ B ^ 6 * T ^ 5 / L ≤ B ^ 3 + B ^ 11 / L := by
  rcases le_total L (B ^ 8) with side | side
  · exact ⟨B, le_rfl, side, by rw [← pow_add]; exact le_add_of_nonneg_left (by positivity)⟩
  let T := L ^ (1 / 8 : ℝ)
  have p : 0 < T := by unfold T; positivity
  have e : T ^ 8 = L := by
    unfold T
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have h : B ≤ T := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) p.le (side.trans e.symm.le)
  refine ⟨T, h, e.ge, le_add_of_le_of_nonneg ?_ (by positivity)⟩
  rw [div_le_iff₀ hl, ← e]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h 3)
    (by positivity : 0 ≤ B ^ 3 * T ^ 5)]

/-- Use the local test when L ≤ B⁷ and the fixed-grid test above it.
The phase estimate can use a larger auxiliary excess without enlarging
the scale of the actual grid test. -/
theorem balanced_energy {H : ℝ} (hh : 1 ≤ H) :
    ∃ C > (0 : ℝ), ∃ B₀ ≥ (1 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L B : ℝ},
      1 ≤ L → Covers t (rect L L) → B₀ ≤ B → (n : ℝ) - L ^ 2 ≤ B ^ 3 →
      H * B ^ 5 ≤ L →
      energy t L (H * (B ^ 3 / L)) ≤ C * (B ^ 3 + price B L) := by
  obtain ⟨K, hk, u, hu, est⟩ := band_estimate
  obtain ⟨C, hc, phase⟩ := centers est hk
  obtain ⟨G, hg, grid⟩ := fixed_grid
  have p := zero_lt_one.trans_le hh
  let B₀ := 10000 + 1/u
  have low : 10000 ≤ B₀ := le_add_of_nonneg_right (by positivity)
  have base : 1 ≤ B₀ := by linarith only [low]
  let J := 1 + 12 * K * √H
  have jp : 0 < J := by unfold J; positivity
  refine ⟨J + G + 16 * C * H ^ 2, by positivity, B₀, base,
    fun {n t L B} hl c b₀ he side => ?_⟩
  have hb := base.trans b₀
  have b := zero_lt_one.trans_le hb
  have l := zero_lt_one.trans_le hl
  have b2 : B₀ ≤ B ^ 2 := b₀.trans (le_self_pow₀ hb (by decide))
  have sc : 1 / B ^ 2 ≤ u := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hu]
    exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10000)).trans b2
  have pp := price_nonneg b.le l.le
  have bn : 0 < B ^ 3 := by positivity
  rcases le_total L (B ^ 7) with lo | hi
  · apply (outer est hk hl c hb he sc hh side lo).trans
    exact mul_le_mul (show J ≤ J + G + 16 * C * H ^ 2 from
      (le_add_of_nonneg_right hg.le).trans (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_left bn.le) pp (by positivity)
  obtain ⟨T, bt, wide, total⟩ := enlarge l b
  have ht := hb.trans bt
  have t0 := b.trans_le bt
  have st := (one_div_le_one_div_of_le (pow_pos b 2) (pow_le_pow_left₀ b.le bt 2)).trans sc
  have e := phase hl c ht (he.trans (pow_le_pow_left₀ b.le bt 3)) st wide
  let a := H * (B ^ 3 / L)
  have pa : 0 < a := by unfold a; positivity
  have sa : a ≤ 1 / 10000 := by
    apply le_trans _ (one_div_le_one_div_of_le (by norm_num) (low.trans b2))
    rw [le_div_iff₀ (by positivity)]
    unfold a
    field_simp
    linarith only [side]
  have big : 1 ≤ a * L := by
    rw [show a * L = H * B ^ 3 by unfold a; field_simp]
    exact one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hb)
  have small := grid hl c (one_le_pow₀ hb) he pa sa big
  have u₁ : a ^ 2 * (C * L * T ^ 5) = C * H ^ 2 * (B ^ 6 * T ^ 5 / L) := by
    unfold a
    field_simp
  have pay := mul_le_mul_of_nonneg_left e (sq_nonneg a)
  rw [u₁] at pay
  have rich := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ C * H ^ 2)
  rw [price_inner l b hi] at pp ⊢
  change energy t L a ≤ _
  linarith only [small, pay, rich, mul_nonneg hg.le pp,
    mul_nonneg jp.le (add_nonneg bn.le pp)]

end SquarePacking.SquareCovering.Profile
