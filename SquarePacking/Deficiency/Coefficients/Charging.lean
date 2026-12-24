module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Split contacts in a limiting square tiling

Each split uses one endpoint of the full edge between its two neighbors.
The incidence map and the direct charge on those full edges are the
geometric inputs. A fully charged edge cannot subsidize another split.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Deficiency.Coefficients.Middle

/-- The shorter piece needs at most an eighth of the neighboring full jump. -/
private theorem shorter {p q x y h : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (len : p + q = 1)
    (hy : 0 ≤ y) (hh : 0 ≤ h) (tri : x ≤ y + h) :
    p * x + q * y ≤ 2 * (p ^ 2 * x + q ^ 2 * y) + h / 8 := by
  have key : p * (1 - 2 * p) * (x - y) ≤ h / 8 := by
    calc
      _ ≤ p * (1 - 2 * p) * h :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp (by linarith))
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (4 * p - 1)) hh]
  rw [show q = 1 - p by linarith]
  nlinarith only [key, mul_nonneg (sq_nonneg (2 * p - 1)) hy]

theorem split_cost {p x y h : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (tri : |x - y| ≤ h) :
    p * x + (1 - p) * y ≤ 2 * (p ^ 2 * x + (1 - p) ^ 2 * y) + h / 8 := by
  have hh := (abs_nonneg _).trans tri
  obtain ⟨l, u⟩ := abs_le.mp tri
  rcases le_total p (1 - p) with le | le
  · exact shorter hp le (by ring) hy hh (by linarith)
  · linarith only [shorter (sub_nonneg.mpr hq) le (by ring) hx hh (x := y) (by linarith)]

variable {S F : Type*} [Fintype S] [Fintype F]

/-- Each split owns a distinct endpoint. Both endpoints together use at
most a quarter of an ordinary full jump. The other edges can pay up to twice
their jump directly. -/
theorem simultaneous (slot : S → F × Bool) (unique : Function.Injective slot)
    (p x y : S → ℝ) (h rate : F → ℝ)
    (lengths : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (jumps : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ |x i - y i| ≤ h (slot i).1)
    (pos : ∀ j, 0 ≤ h j) (direct : ∀ j, rate j ≤ 2)
    (ordinary : ∀ i, rate (slot i).1 ≤ 1) :
    (∑ i, (p i * x i + (1 - p i) * y i)) + (∑ j, rate j * h j) ≤
      2 * ((∑ i, (p i ^ 2 * x i + (1 - p i) ^ 2 * y i)) + ∑ j, h j) := by
  classical
  let spare (a : F × Bool) := (2 - rate a.1) * h a.1 / 2
  have bound : (∑ i, h (slot i).1 / 8) ≤ ∑ j, (2 - rate j) * h j := by
    calc
      _ ≤ ∑ i, spare (slot i) := by
        refine sum_le_sum fun i _ => ?_
        unfold spare
        nlinarith [ordinary i, pos (slot i).1]
      _ = ∑ a ∈ univ.image slot, spare a := (sum_image unique.injOn).symm
      _ ≤ ∑ a, spare a := sum_le_univ_sum_of_nonneg fun a =>
        div_nonneg (mul_nonneg (sub_nonneg.mpr (direct a.1)) (pos a.1)) (by norm_num)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        unfold spare
        ring
  have le := sum_le_sum (s := univ) fun i _ =>
    split_cost (lengths i).1 (lengths i).2 (jumps i).1 (jumps i).2.1 (jumps i).2.2
  conv_rhs at le => rw [sum_add_distrib, ← mul_sum]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at bound
  linarith only [le, bound]

/-- The two perpendicular strips use complementary weights. -/
theorem strips {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    a * (s * x + t * y) + b * ((1 - s) * x + (1 - t) * y) ≤ x + y := by
  have left := mul_le_mul_of_nonneg_right ha (add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy))
  have right := mul_le_mul_of_nonneg_right hb (add_nonneg
    (mul_nonneg (show 0 ≤ 1 - s by linarith) hx) (mul_nonneg (show 0 ≤ 1 - t by linarith) hy))
  linarith only [left, right]

/-- On long contacts the increased weight fits inside the squared-length charge. -/
theorem long_contact {ρ l ζ w : ℝ} (hr : 0 ≤ ρ) (small : ρ ≤ 1 / 4)
    (len : 1 - ρ ≤ l) (hz : 0 ≤ ζ) (hz' : ζ ≤ 1) (hw : w ≤ 1) :
    (ζ + 2 * (1 - 2 * ρ) * w * (1 - ζ)) * l ≤ 2 * l ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ 2 * (1 - 2 * ρ) * (1 - ζ) from
      mul_nonneg (by linarith) (by linarith))
  have bound : ζ + 2 * (1 - 2 * ρ) * w * (1 - ζ) ≤ 2 * l := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - 4 * ρ by linarith) hz]
  nlinarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ l by linarith)]

/-- The two midpoint inequalities and the phase comparison imply the
slab bound, including the accumulated error. -/
theorem slab {p a b L R F ε : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (area : 2 * (p * L + (1 - p) * R) ≤ 2 * F + ε)
    (left : p * |b - a| ≤ 2 * L + ε) (right : (1 - p) * |b - a| ≤ 2 * R + ε)
    (phase : |2 * (L - R) - (a + b)| ≤ ε) :
    |(|a| - |b|)| ≤ 2 * F + 3 * ε := by
  have diff := abs_abs_sub_abs_le_abs_sub a b
  rw [abs_sub_comm a b] at diff
  have add := abs_abs_sub_abs_le_abs_sub a (-b)
  rw [abs_neg, sub_neg_eq_add] at add
  obtain ⟨lo, hi⟩ := abs_le.mp phase
  have hq' : 0 ≤ 1 - p := sub_nonneg.mpr hq
  rcases le_total 0 (a + b) with h | h
  · rw [abs_of_nonneg h] at add
    linarith only [area, right, mul_le_mul_of_nonneg_left lo hp,
      mul_le_mul_of_nonneg_left diff hq', mul_le_mul_of_nonneg_left add hp,
      mul_le_mul_of_nonneg_left (show 0 ≤ ε from (abs_nonneg _).trans phase) hq']
  · rw [abs_of_nonpos h] at add
    linarith only [area, left, mul_le_mul_of_nonneg_left hi hq',
      mul_le_mul_of_nonneg_left diff hp, mul_le_mul_of_nonneg_left add hq',
      mul_le_mul_of_nonneg_left (show 0 ≤ ε from (abs_nonneg _).trans phase) hp]

end SquarePacking.Deficiency.Coefficients.Middle
