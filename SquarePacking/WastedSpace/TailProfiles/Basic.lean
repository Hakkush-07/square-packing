module

public import SquarePacking.WastedSpace.TiltScales.Tails.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Profiles and the cost of assigning a rectangle to each exponent -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Tails Real Set

abbrev Domain := Ioc (0 : ℝ) (2 / 5)

/-- We extend profiles by zero off the interval (0, 2/5]. -/
def Profile (c : ℝ → ℝ) := (∀ b, 0 ≤ c b) ∧ ∀ b, c b ≠ 0 → b ∈ Domain

/-- Upper bound on the unordered sum of the square roots. -/
def Budget (c : ℝ → ℝ) (K : ℝ) := ∀ S : Finset ℝ, ∑ b ∈ S, √(c b) ≤ K

variable {c : ℝ → ℝ} {K b L : ℝ}

theorem Budget.nonneg (bd : Budget c K) : 0 ≤ K := by simpa using bd ∅

theorem Budget.point (bd : Budget c K) (b : ℝ) : √(c b) ≤ K := by simpa using bd {b}

theorem Budget.summable (bd : Budget c K) : Summable fun b => √(c b) :=
  summable_of_sum_le (fun _ => sqrt_nonneg _) bd

theorem Budget.total (bd : Budget c K) (p : Profile c) : Summable c := by
  refine Summable.of_nonneg_of_le p.1 (f := fun b => K * √(c b)) (fun b => ?_)
    (bd.summable.mul_left _)
  linarith only [Real.sq_sqrt (p.1 b),
    mul_le_mul_of_nonneg_right (bd.point b) (sqrt_nonneg (c b))]

theorem Budget.countable (bd : Budget c K) (p : Profile c) :
    (Function.support c).Countable := (bd.total p).countable_support

def root (L b : ℝ) := √(threshold L b)
def weight (L b : ℝ) := root L b ^ 3

/-- The desired count before integer rounding. -/
def target (c : ℝ → ℝ) (L b : ℝ) := c b * cost L ^ 2 / weight L b

def ratio {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (b : ℝ) :=
  (P.tiltTail (threshold L b) : ℝ) * weight L b / cost L ^ 2

theorem root_pos (hl : 0 < L) (b : ℝ) : 0 < root L b :=
  sqrt_pos.mpr (threshold_pos hl b)

theorem root_sq (hl : 0 < L) (b : ℝ) : root L b ^ 2 = threshold L b :=
  sq_sqrt (threshold_pos hl b).le

theorem weight_pos (hl : 0 < L) (b : ℝ) : 0 < weight L b := pow_pos (root_pos hl b) 3

theorem cost_pos (hl : 0 < L) : 0 < cost L := rpow_pos_of_pos hl _

theorem ratio_eq {n : ℕ} (hl : 0 < L) (P : Packing (Fin n) L L) (b : ℝ) :
    ratio P b = (P.tiltTail (L ^ (-b)) : ℝ) / L ^ (6 / 5 + 3 * b / 2 : ℝ) := by
  have eq : cost L ^ 2 / weight L b = L ^ (6 / 5 + 3 * b / 2 : ℝ) := by
    rw [weight, root, sqrt_eq_rpow, ← rpow_mul_natCast (threshold_pos hl b).le, cost, threshold,
      ← rpow_mul_natCast hl.le, ← rpow_mul hl.le, ← rpow_sub hl]
    congr 1
    push_cast
    ring
  rw [← eq, div_div_eq_mul_div]
  rfl

/-- Only the endpoint needs a reserve independent of its coefficient. -/
def share (c : ℝ → ℝ) (b : ℝ) :=
  2 * √(c b) + if b = 2 / 5 then 1 + 4 * c b else 0

def allowance (K : ℝ) := 2 * K + (1 + 4 * K ^ 2)
def wasteFactor (K : ℝ) := 2402 + 1400 * allowance K

theorem allowance_pos (hk : 0 ≤ K) : 0 < allowance K := by unfold allowance; positivity

theorem shares (p : Profile c) (b : ℝ) : 2 * √(c b) ≤ share c b := by
  unfold share
  split <;> linarith [p.1 b]

theorem share_pos (p : Profile c) (hb : c b ≠ 0) : 0 < share c b :=
  lt_of_lt_of_le (mul_pos (by norm_num) (sqrt_pos.mpr (lt_of_le_of_ne (p.1 b) (Ne.symm hb))))
    (shares p b)

theorem share_sum (bd : Budget c K) (S : Finset ℝ) :
    ∑ b ∈ S, share c b ≤ allowance K := by
  unfold share allowance
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  have u : c (2 / 5) ≤ K ^ 2 := (sqrt_le_iff.mp (bd.point _)).2
  split <;> linarith [bd S, sq_nonneg K]

theorem scale_small (p : Profile c) (hb : c b ≠ 0) :
    Tendsto (fun L => root L b) atTop (nhds 0) := by
  simpa [root] using (small (p.2 b hb).1).sqrt

theorem scale_lower (hl : 1 ≤ L) (hb : b ∈ Domain) :
    1 ≤ root L b * scale L := by
  have lp := zero_lt_one.trans_le hl
  have h : threshold L (2 / 5) ≤ threshold L b :=
    rpow_le_rpow_of_exponent_le hl (neg_le_neg hb.2)
  rw [(powers lp).2.2.1] at h
  have sp : 0 < scale L := rpow_pos_of_pos lp _
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_pos (root_pos lp b) sp).le
  rw [one_pow, mul_pow, root_sq lp]
  exact (div_le_iff₀ (by positivity)).mp h

theorem unit_share (p : Profile c) (hb : c b ≠ 0) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ share c b * cost L * root L b ^ 3 := by
  have bp := share_pos p hb
  let F := max 1 (1 / share c b)
  have one : 1 ≤ F := le_max_left ..
  have fp := zero_lt_one.trans_le one
  by_cases e : b = 2 / 5
  · filter_upwards [eventually_ge_atTop 1] with L hl
    have w := pow_le_pow_left₀ zero_le_one (scale_lower hl (p.2 b hb)) 3
    rw [one_pow, mul_pow, (powers (zero_lt_one.trans_le hl)).2.1] at w
    have g : 1 ≤ share c b := by
      simp only [share, e, ↓reduceIte]
      linarith [p.1 (2 / 5), sqrt_nonneg (c (2 / 5))]
    linarith only [w, mul_le_mul_of_nonneg_right g
      (mul_nonneg (cost_pos (zero_lt_one.trans_le hl)).le
        (pow_pos (root_pos (zero_lt_one.trans_le hl) b) 3).le)]
  filter_upwards [separate (lt_of_le_of_ne (p.2 b hb).2 e) (F ^ 2),
    eventually_gt_atTop 0] with L sep hl
  have sp : 0 < scale L := rpow_pos_of_pos hl _
  have a : F ≤ root L b * scale L := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_pos (root_pos hl _) sp).le
    rw [mul_pow, root_sq hl]
    rw [(powers hl).2.2.1, mul_one_div] at sep
    exact ((div_lt_iff₀ (by positivity)).mp sep).le
  have w := (le_self_pow₀ one (by decide : 3 ≠ 0)).trans (pow_le_pow_left₀ fp.le a 3)
  rw [mul_pow, (powers hl).2.1] at w
  linarith only [(div_le_iff₀ bp).mp ((le_max_right ..).trans w)]

end SquarePacking.WastedSpace.TailProfiles
