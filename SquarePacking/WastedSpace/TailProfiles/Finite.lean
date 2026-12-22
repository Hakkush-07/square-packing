module

public import SquarePacking.WastedSpace.TailProfiles.Basic
public import SquarePacking.WastedSpace.TailProfiles.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Packing any fixed finite part of a profile -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Staircase Tails Real Set

variable {c : ℝ → ℝ} {K b L : ℝ}

def width (c : ℝ → ℝ) (K L b : ℝ) :=
  L / (4 * allowance K) * share c b + if b = 2 / 5 then L / 4 else 0

theorem width_sum (bd : Budget c K) (hl : 0 < L) (S : Finset ℝ) :
    ∑ b ∈ S, width c K L b ≤ L / 2 := by
  have wp := allowance_pos bd.nonneg
  unfold width
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  have h := mul_le_mul_of_nonneg_left (share_sum bd S)
    (by positivity : 0 ≤ L / (4 * allowance K))
  rw [show L / (4 * allowance K) * allowance K = L / 4 by field_simp] at h
  split <;> linarith

private theorem small_width (p : Profile c) (bd : Budget c K) (hb : c b ≠ 0) :
    ∀ᶠ L : ℝ in atTop, c b * cost L ≤ width c K L b * share c b * threshold L b := by
  have wp := allowance_pos bd.nonneg
  have rp := share_pos p hb
  have cp := (p.1 b).lt_of_ne hb.symm
  by_cases e : b = 2 / 5
  · have big : 4 * c b ≤ share c b := by
      simp only [share, e, ↓reduceIte]
      linarith [sqrt_nonneg (c (2 / 5))]
    filter_upwards [eventually_gt_atTop 0] with L hl
    have id : L * threshold L b = cost L := by
      rw [e, (powers hl).2.2.1, ← (powers hl).2.1]
      have vp : 0 < scale L := rpow_pos_of_pos hl _
      nth_rw 1 [← (powers hl).1]
      field_simp
    have lb : L / 4 ≤ width c K L b := by
      unfold width
      rw [ite_eq_left e]
      exact le_add_of_nonneg_left (by positivity)
    have w := mul_le_mul lb big (by positivity) (by linarith)
    rw [← id]
    linarith only [mul_le_mul_of_nonneg_right w (threshold_pos hl b).le]
  filter_upwards [separate (lt_of_le_of_ne (p.2 b hb).2 e) (4 * allowance K),
    eventually_gt_atTop 0] with L sep hl
  have id : L * threshold L (2 / 5) = cost L := by
    rw [threshold, cost, mul_comm, ← rpow_add_one hl.ne']
    norm_num
  have sq : c b ≤ share c b ^ 2 :=
    (sqrt_le_iff.mp (by linarith [shares p b, sqrt_nonneg (c b)] :
      √(c b) ≤ share c b)).2
  rw [← id, width, ite_eq_right e, add_zero]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left sep.le cp.le,
    mul_le_mul_of_nonneg_right sq (threshold_pos hl b).le]

def price (c : ℝ → ℝ) (L b : ℝ) := share c b * cost L

private theorem part (p : Profile c) (bd : Budget c K) (hb : c b ≠ 0) :
    ∀ᶠ L : ℝ in atTop, 0 ≤ width c K L b ∧ ∃ (B H : ℕ) (γ : ℝ),
      (B : ℝ) ≤ width c K L b ∧ (H : ℝ) ≤ scale L ^ 5 / 2 ∧
      ∀ {A : Set ℝ}, 0 ∈ A → -threshold L b ∈ A → γ ∈ A →
        Supplies A (box B H) (B * (H : ℝ) - 1400 * price c L b)
          (atAngle (-threshold L b) (target c L b - 200 * price c L b ^ 2) +
            atAngle 0 (B * (H : ℝ) - target c L b)) := by
  have rp := share_pos p hb
  have cp := (p.1 b).lt_of_ne hb.symm
  have lim := (((scale_small p hb).pow 3).const_mul (200 * share c b ^ 2))
  filter_upwards [unit_share p hb, small_width p bd hb, eventually_gt_atTop 1,
    (scale_small p hb).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000)),
    lim.eventually (ge_mem_nhds (by simpa using cp : 200 * share c b ^ 2 * 0 ^ 3 < c b)),
    large_scale.eventually_ge_atTop (12 * share c b)]
    with L large wide hl small enough big
  let v := scale L
  let s := root L b
  let R := cost L
  have lp := zero_lt_one.trans hl
  have sp : 0 < s := root_pos lp _
  have vp : 0 < v := rpow_pos_of_pos lp _
  have rp' : 0 < R := cost_pos lp
  have u : 0 < price c L b := mul_pos rp rp'
  have lo : 200 * price c L b ^ 2 ≤ target c L b := by
    rw [target, weight, le_div_iff₀ (by positivity : 0 < s ^ 3), price, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right enough (sq_nonneg (cost L))]
  have hi : target c L b * s ^ 3 ≤ price c L b ^ 2 := by
    rw [target, weight, div_mul_cancel₀ _ (pow_pos sp 3).ne', price, mul_pow]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mp
      (by linarith [shares p b, sqrt_nonneg (c b)] : √(c b) ≤ share c b)).2 (sq_nonneg _)
  obtain ⟨B, H, γ, bw, hh, build⟩ := patch sp small u large lo hi
  have bound : (B : ℝ) ≤ width c K L b := by
    apply le_of_mul_le_mul_right _ u
    apply bw.trans
    apply le_of_mul_le_mul_right _ (pow_pos sp 2)
    rw [mul_assoc, ← pow_succ' s 2, target, weight, div_mul_cancel₀ _ (pow_pos sp 3).ne',
      show s ^ 2 = threshold L b from root_sq lp b, price]
    linarith only [mul_le_mul_of_nonneg_right wide rp'.le]
  rw [show s ^ 2 = threshold L b from root_sq lp b] at build
  refine ⟨(Nat.cast_nonneg B).trans bound, B, H, γ, bound, ?_, build⟩
  have sv : 1 ≤ s * v := scale_lower hl.le (p.2 b hb)
  unfold price at hh
  rw [← (powers lp).2.1] at hh
  change 12 * share c b ≤ v at big
  change _ ≤ v ^ 5 / 2
  change H * s ≤ 6 * (share c b * v ^ 3) at hh
  linarith only [mul_le_mul_of_nonneg_right hh vp.le,
    mul_le_mul_of_nonneg_left sv (Nat.cast_nonneg (α := ℝ) H),
    mul_le_mul_of_nonneg_right big (pow_pos vp 4).le]

def total (c : ℝ → ℝ) (S : Finset ℝ) (L : ℝ) (β z : ℝ) :=
  ledger S (target c L) (fun b => -threshold L b) (price c L) β (L ^ 2) z (220 * cost L ^ 2)

def Prepared (c : ℝ → ℝ) (K L : ℝ) (S : Finset ℝ) :=
  ∃ (A : Finset ℝ) (β z : ℝ), A.card ≤ 3 + 2 * S.card ∧
    |β| < threshold L (2 / 5) ∧ 0 ∈ A ∧ β ∈ A ∧
    (∀ b ∈ S, -threshold L b ∈ A ∧ threshold L b < Real.pi / 4) ∧
    Supplies (A : Set ℝ) (box L L) (L ^ 2 - wasteFactor K * cost L) (total c S L β z)

theorem finite (p : Profile c) (bd : Budget c K) {S : Finset ℝ}
    (support : ∀ b ∈ S, c b ≠ 0) :
    ∀ᶠ L : ℝ in atTop, Prepared c K L S := by
  have ok := (eventually_all_finset S).mpr fun b hb => part p bd (support b hb)
  have tiny := (eventually_all_finset S).mpr fun b hb =>
    (small (p.2 b (support b hb)).1).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4))
  filter_upwards [ok, tiny, large_scale.eventually_ge_atTop 4000000,
    eventually_gt_atTop 0] with L parts lt hv hl
  obtain ⟨vl, vr, vt, _⟩ := powers hl
  obtain ⟨A, β, z, size, sm, zero, stack, mem, fit⟩ :=
    assemble (S := S) (Z := target c L) (t := fun b => -threshold L b) (u := price c L)
      hv (by rw [vl]; exact width_sum bd hl S) parts
  rw [vl, vr, show scale L ^ 6 = cost L ^ 2 by rw [← vr, ← pow_mul]] at fit
  refine ⟨A, β, z, size, by rwa [vt], zero, stack, fun b hb => ⟨mem b hb, lt b hb⟩,
    fit.lower ?_ le_rfl⟩
  unfold price wasteFactor
  rw [← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (share_sum bd S) (cost_pos hl).le]

end SquarePacking.WastedSpace.TailProfiles
