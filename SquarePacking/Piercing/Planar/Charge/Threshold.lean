module

public import SquarePacking.Piercing.Planar.Charge.Heron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Area thresholds for the edge charges

At fixed base and area, a triangle has the smallest signed circumcentre
height when the altitude is centred. Comparing this height with the height
needed for a prescribed disk depth leads to two polynomials in t² − 1 with
positive coefficients.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

def positiveThreshold (y : ℝ) := 0.415 + 0.145 * y

def nonnegThreshold (y : ℝ) := 0.396 + 0.121 * y

variable {t p A B d y : ℝ}

/-- Take the edge endpoints to be (±t/2,0), the third vertex (x,h) and the
circumcentre (0,p). The horizontal offset x only increases the height p. -/
theorem height_lower_bound {x h : ℝ} (ht : 0 < t) (hh : 0 < h) (ha : A = t * h / 2)
    (hc : x ^ 2 + (h - p) ^ 2 = t ^ 2 / 4 + p ^ 2) :
    A / t - t ^ 3 / (16 * A) ≤ p := by
  subst A
  field_simp
  linarith only [hc, sq_nonneg x]

private theorem height_mono (ht : 0 < t) (hb : 0 < B) (ha : B ≤ A) :
    B / t - t ^ 3 / (16 * B) ≤ A / t - t ^ 3 / (16 * A) := by
  exact sub_le_sub (div_le_div_of_nonneg_right ha ht.le)
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ha (by norm_num)))

/-- A strictly larger signed height suffices even when the desired depth
is below 1/2. -/
theorem lt_depth (ht : 1 < t) (hd : 0 < d) (hp : d / 2 - (t ^ 2 - 1) / (8 * d) < p) :
    d < depth t p := by
  by_contra! h
  unfold depth at h
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_sub_left_of_add_le h) 2
  rw [Real.sq_sqrt (by nlinarith only [sq_nonneg p, ht])] at h₁
  field_simp at hp
  linarith only [h₁, hp]

private theorem depth_of_threshold (ht : 1 < t) (hd : 0 < d) (hb : 0 < B)
    (hp : A / t - t ^ 3 / (16 * A) ≤ p) (ha : B ≤ A) (hy : y = t ^ 2 - 1)
    (hc : 0 ≤ 8 * d - 2 * y / d)
    (poly : 0 < 16 * B ^ 2 - (1 + y) ^ 2 - (8 * d - 2 * y / d) * B * (1 + y / 2)) :
    d < depth t p := by
  have ht₀ : 0 < t := by linarith only [ht]
  have upper : t ≤ 1 + y / 2 := by linarith only [sq_nonneg (t - 1), hy]
  have hy' : (1 + y) ^ 2 = t ^ 4 := by rw [hy]; ring
  rw [hy'] at poly
  apply lt_depth ht hd
  rw [← hy, show d / 2 - y / (8 * d) = (8 * d - 2 * y / d) / 16 by ring]
  refine lt_of_lt_of_le ?_ ((height_mono ht₀ hb ha).trans hp)
  generalize 8 * d - 2 * y / d = c at hc poly ⊢
  field_simp
  linarith only [poly, mul_le_mul_of_nonneg_left upper (mul_nonneg hc hb.le)]

private theorem positive_poly (hy : 0 ≤ y) :
    0 < 16 * positiveThreshold y ^ 2 - (1 + y) ^ 2 -
      (8 * 0.528 - 2 * y / 0.528) * positiveThreshold y * (1 + y / 2) := by
  unfold positiveThreshold
  ring_nf
  positivity

private theorem nonneg_poly (hy : 0 ≤ y) :
    0 < 16 * nonnegThreshold y ^ 2 - (1 + y) ^ 2 -
      (8 * 0.472 - 2 * y / 0.472) * nonnegThreshold y * (1 + y / 2) := by
  unfold nonnegThreshold
  ring_nf
  positivity

theorem charge_eq_of_area (ht : 1 < t) (hT : t ≤ 1.2)
    (hp : A / t - t ^ 3 / (16 * A) ≤ p) (ha : positiveThreshold (t ^ 2 - 1) ≤ A) :
    charge t p = 1 / 80 := by
  have hy : 0 ≤ t ^ 2 - 1 := by nlinarith only [ht]
  have hd : 0.528 < depth t p := by
    apply depth_of_threshold ht (by norm_num) (by unfold positiveThreshold; positivity)
      hp ha rfl _ (positive_poly hy)
    norm_num
    nlinarith only [ht, hT]
  simp [charge, ht, hT, hd.le]

theorem charge_nonneg_of_area (ht : 1 < t) (hT : t ≤ 1.2)
    (hp : A / t - t ^ 3 / (16 * A) ≤ p) (ha : nonnegThreshold (t ^ 2 - 1) ≤ A) :
    0 ≤ charge t p := by
  have hy : 0 ≤ t ^ 2 - 1 := by nlinarith only [ht]
  have hd : 0.472 < depth t p := by
    apply depth_of_threshold ht (by norm_num) (by unfold nonnegThreshold; positivity)
      hp ha rfl _ (nonneg_poly hy)
    norm_num
    nlinarith only [ht, hT]
  simp only [charge, ht, hT, and_self, ↓reduceIte, hd.not_ge]
  split <;> norm_num

variable {a b : ℝ}

theorem charge_eq_of_heron (ht : 1 < t) (hT : t ≤ 1.2) (hA : 0 < A) (h : Heron a b t A)
    (ha : positiveThreshold (t ^ 2 - 1) ≤ A) :
    charge t (sideHeight t a b A) = 1 / 80 :=
  charge_eq_of_area ht hT (sideHeight_lower_bound (zero_lt_one.trans ht) hA h) ha

theorem charge_nonneg_of_heron (ht : 1 < t) (hT : t ≤ 1.2) (hA : 0 < A) (h : Heron a b t A)
    (ha : nonnegThreshold (t ^ 2 - 1) ≤ A) :
    0 ≤ charge t (sideHeight t a b A) :=
  charge_nonneg_of_area ht hT (sideHeight_lower_bound (zero_lt_one.trans ht) hA h) ha

end SquarePacking.Piercing.Planar
