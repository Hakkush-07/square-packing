module

public import SquarePacking.WastedSpace.TailProfiles.Finite
public import SquarePacking.WastedSpace.TiltScales.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-sided counts from the prescribed signed angles -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Tails Staircase TiltScales

variable {L K D : ℝ} {c : ℝ → ℝ} {S : Finset ℝ}

private def test (A : Finset ℝ) (w p : ℝ → ℝ) := ∑ x ∈ A, p x * w x

private theorem linear (A : Finset ℝ) (w p q : ℝ → ℝ) :
    test A w (p + q) = test A w p + test A w q := by
  simp [test, add_mul, Finset.sum_add_distrib]

private theorem value {A : Finset ℝ} {x : ℝ} (hx : x ∈ A) (w : ℝ → ℝ) (r : ℝ) :
    test A w (atAngle x r) = r * w x := by
  simp [test, atAngle, ite_mul, hx]

private theorem upper {n : ℕ} {A : Finset ℝ} (P : Packing (Fin n) L L)
    (ha : ∀ i, (P.tile i).angle ∈ A)
    {p : ℝ → ℝ} (hp : ∀ θ, p θ - D ≤ copies P.tile θ)
    {w : ℝ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ D) :
    test A w p ≤ (∑ i, w (P.tile i).angle) + A.card * D := by
  have aux (x : ℝ) : p x * w x ≤ copies P.tile x * w x + D := by
    linarith only [mul_le_mul_of_nonneg_right (hp x) (hw x).1,
      mul_le_of_le_one_right hd (hw x).2]
  apply (Finset.sum_le_sum (s := A) fun x _ => aux x).trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  unfold copies
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [ite_mul, ha i]

private theorem cost_sq (hl : 0 < L) (bd : Budget c K) (p : Profile c) :
    ∑ b ∈ S, (price c L b) ^ 2 ≤ allowance K ^ 2 * cost L ^ 2 := by
  have u : ∑ b ∈ S, price c L b ≤ allowance K * cost L := by
    unfold price
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (share_sum bd S) (cost_pos hl).le
  have pos (b : ℝ) : 0 ≤ price c L b := mul_nonneg
    ((by positivity : 0 ≤ 2 * √(c b)).trans (shares p b)) (cost_pos hl).le
  calc
    _ ≤ ∑ b ∈ S, allowance K * cost L * price c L b := by
      apply Finset.sum_le_sum
      intro b hb
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun b _ => pos b) hb).trans u) (pos b)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_pow, sq]
      exact mul_le_mul_of_nonneg_left u (mul_pos (allowance_pos bd.nonneg) (cost_pos hl)).le

def errorFactor (K D : ℝ) := 220 + 200 * allowance K ^ 2 + D

private theorem bound {β z : ℝ} {A : Finset ℝ} {n : ℕ} (P : Packing (Fin n) L L)
    (hl : 0 < L) (bd : Budget c K) (p : Profile c) (hd : 0 ≤ D)
    (card : (A.card : ℝ) ≤ cost L) (zero : 0 ∈ A) (stack : β ∈ A)
    (targets : ∀ b ∈ S, -threshold L b ∈ A)
    (ha : ∀ i, (P.tile i).angle ∈ A)
    (hp : ∀ θ, total c S L β z θ - D * cost L ≤ copies P.tile θ)
    {w : ℝ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) (same : w β = w 0) :
    L ^ 2 * w 0 + (∑ b ∈ S, target c L b * (w (-threshold L b) - w 0)) ≤
      (∑ i, w (P.tile i).angle) + errorFactor K D * cost L ^ 2 := by
  have u := upper P ha hp hw (mul_nonneg hd (cost_pos hl).le)
  have eq : test A w (∑ b ∈ S, atAngle (-threshold L b)
      (target c L b - 200 * price c L b ^ 2)) =
      ∑ b ∈ S, (target c L b - 200 * price c L b ^ 2) * w (-threshold L b) := by
    unfold test
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b hb => value (targets b hb) w _
  unfold total ledger at u
  rw [linear, linear, value zero, eq, value stack, same, sub_mul, Finset.sum_mul] at u
  have slack : ∑ b ∈ S, price c L b ^ 2 * w (-threshold L b) ≤
      allowance K ^ 2 * cost L ^ 2 :=
    (Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (sq_nonneg _)
      (hw (-threshold L b)).2).trans (cost_sq hl bd p)
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib,
    mul_assoc (200 : ℝ), ← Finset.mul_sum] at u ⊢
  unfold errorFactor
  linarith only [slack, u, mul_le_of_le_one_right (sq_nonneg (cost L)) (hw 0).2,
    mul_le_mul_of_nonneg_right card (mul_nonneg hd (cost_pos hl).le)]

def prediction (c : ℝ → ℝ) (S : Finset ℝ) (L b : ℝ) :=
  ∑ j ∈ S, if threshold L b ≤ threshold L j then target c L j else 0

private def tilt (θ : ℝ) := |((4 * θ : ℝ) : Real.Angle).toReal| / 4

private theorem tilt_eq {θ : ℝ} (small : |θ| < Real.pi / 4) : tilt θ = |θ| := by
  obtain ⟨l, u⟩ := abs_lt.mp small
  rw [tilt, Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith),
    abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  ring

/-- A single bound, uniform in the threshold and in the number of
prescribed coefficients. The same estimate survives trimming. -/
theorem counts {β z : ℝ} {A : Finset ℝ} {n : ℕ} (P : Packing (Fin n) L L)
    (hl : 1 < L) (tiny : threshold L (2 / 5) < Real.pi / 4)
    (bd : Budget c K) (p : Profile c) (hd : 0 ≤ D)
    (card : (A.card : ℝ) ≤ cost L) (zero : 0 ∈ A) (stack : β ∈ A)
    (sm : |β| < threshold L (2 / 5))
    (targets : ∀ b ∈ S, -threshold L b ∈ A ∧ threshold L b < Real.pi / 4)
    (ha : ∀ i, (P.tile i).angle ∈ A)
    (hp : ∀ θ, total c S L β z θ - D * cost L ≤ copies P.tile θ)
    {b : ℝ} (hb : b ∈ Domain) :
    |(P.tiltTail (threshold L b) : ℝ) - prediction c S L b| ≤
      errorFactor K D * cost L ^ 2 := by
  have lp := zero_lt_one.trans hl
  let y := threshold L b
  have yp : 0 < y := threshold_pos lp _
  have below : |β| < y := sm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hl.le (neg_le_neg hb.2))
  let w (x : ℝ) := if y ≤ tilt x then (1 : ℝ) else 0
  have hw (x) : w x ∈ Set.Icc (0 : ℝ) 1 := by unfold w; split <;> norm_num
  have hz : w 0 = 0 := by simp [w, tilt_eq (θ := 0) (by simp [Real.pi_pos]), yp.not_ge]
  have hwβ : w β = 0 := by simp [w, tilt_eq (sm.trans tiny), below.not_ge]
  have sum : (∑ i, w (P.tile i).angle) = (P.tiltTail y : ℝ) := by
    unfold w
    rw [Finset.sum_boole]
    rfl
  have eq : (∑ j ∈ S, target c L j * w (-threshold L j)) = prediction c S L b := by
    apply Finset.sum_congr rfl
    intro j hj
    have small : |-threshold L j| < Real.pi / 4 := by
      rw [abs_neg, abs_of_pos (threshold_pos lp _)]
      exact (targets j hj).2
    simp [w, tilt_eq small, abs_of_pos (threshold_pos lp j), y]
  have applyTest {w : ℝ → ℝ} := bound P lp bd p hd card zero stack
    (w := w) (S := S) (fun j hj => (targets j hj).1) ha hp
  have low := applyTest hw (hwβ.trans hz.symm)
  have high := applyTest (w := fun x => 1 - w x)
    (fun x => ⟨by linarith [(hw x).2], by linarith [(hw x).1]⟩) (by rw [hwβ, hz])
  simp only [hz, sub_zero, mul_zero, zero_add, mul_one,
    show ∀ w : ℝ, 1 - w - 1 = -w from fun w => by ring,
    mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum, eq] at low high
  change |(P.tiltTail y : ℝ) - _| ≤ _
  have area : (n : ℝ) ≤ L ^ 2 := by simpa [sq] using P.card_le_area lp.le lp.le
  rw [abs_le]
  constructor <;> linarith only [low, high, area]

end SquarePacking.WastedSpace.TailProfiles
