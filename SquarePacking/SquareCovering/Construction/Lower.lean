module

public import SquarePacking.SquareCovering.Construction.Sheared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The first piece uses at most `N²` tiles -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

namespace Scale

variable (s : Scale)

def lower : Region := fun x y =>
  0 ≤ x ∧ x ≤ s.W + s.z * y ∧ s.p * x ≤ y ∧ y ≤ s.D + s.q * x

/-- The left edge of each stack is one unit of horizontal intercept
from its right edge. The stack covers slightly more than that. -/
def base (j : ℕ) := (j + 1 : ℝ) * s.g - s.z + s.p * (s.W - j - 1)

def column (j : ℕ) : Region := strip s.z (s.W - j - 1) (s.W - j)
  (s.base j) (s.N - 1 - j - 3 * s.z)

theorem column_cost {j : ℕ} (hj : j < s.N - 1) :
    Build s.angles (s.N - 1 - (j : ℝ)) (s.column j) := by
  have len : (↑(s.N - 1 - j) : ℝ) = s.N - 1 - (j : ℝ) := by
    rw [Nat.cast_sub hj.le, Nat.cast_sub (by omega : 1 ≤ s.N), Nat.cast_one]
  have span : s.β * (s.N - 1 - j - 3 * s.z) + s.z ≤ (↑(s.N - 1 - j) : ℝ) := by
    rw [len]
    have extra := mul_le_mul_of_nonneg_right s.b_up (Nat.cast_nonneg s.N)
    linarith only [extra, mul_le_mul_of_nonneg_left s.zN s.hz.le, s.bs, s.hz,
      mul_le_mul_of_nonneg_right s.bs.le (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_right s.bs.le s.hz.le]
  have a := Build.stacks s.down s.hz.le s.hb s.sq (s.W - j - 1) (s.base j)
    (by decide : 0 < 1) (by omega : 0 < s.N - 1 - j) span
  refine a.mono (by rw [Nat.cast_one, one_mul, len]) ?_
  rintro x y ⟨⟨l, r⟩, hy⟩
  exact ⟨⟨l, by push_cast; linarith only [r, s.bs]⟩, hy⟩

theorem columns_cost : Build s.angles (s.N * (s.N - 1 : ℝ) / 2)
    (fun x y => ∃ j < s.N - 1, s.column j x y) := by
  have rows (j : ℕ) (hj : j < s.N - 1) :
      Build s.angles (s.N - 1 + -1 * (j : ℝ)) (s.column j) := by
    simpa [sub_eq_add_neg] using s.column_cost hj
  refine (Build.layers (s.N - 1) (s.N - 1) (-1) s.column rows).mono ?_ (fun _ _ h => h)
  rw [Nat.cast_sub s.hN, Nat.cast_one]
  exact le_of_eq (by ring)

/-- Enough tilted tiles remain at each row up to the specified intercept. -/
private theorem reaches {i : ℕ} (hi : i < s.N) {x y : ℝ}
    (h : x - s.z * y ≤ s.W - i) (hy : y ≤ 2 * s.N)
    (cut : y - s.p * x ≤ (i + 1 : ℝ) * s.g - s.z) :
    x + s.q * y < s.g * (s.N - i + i * s.q) := by
  have short : x ≤ s.N - (i : ℝ) + 1 := by
    unfold W at h
    linarith only [h, mul_le_mul_of_nonneg_left hy s.hz.le, s.zN, s.hr]
  have bound : s.z * x ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left short s.hz.le, s.zN', s.hz,
      mul_nonneg s.hz.le (Nat.cast_nonneg i)]
  have quad : s.p ^ 2 * x ≤ 2 * s.z * (s.N - i + 1 : ℝ) + 4 * s.p := by
    rw [s.p_sq]
    linarith only [mul_le_mul_of_nonneg_left short s.hz.le,
      mul_le_mul_of_nonneg_left bound s.hp.le]
  have iz := mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ s.N by exact_mod_cast hi.le) s.hz.le
  have prod := mul_le_mul_of_nonneg_left (iz.trans s.zN) s.hp.le
  have price := mul_le_mul_of_nonneg_left cut s.hp.le
  have extra := mul_nonneg (mul_nonneg s.hz.le (Nat.cast_nonneg i)) s.hq.le
  have slack := s.slack
  have pos := s.hp
  unfold W at h
  unfold g at price ⊢
  have turn : s.q = s.p - s.z := by unfold p; ring
  rw [turn] at extra ⊢
  linarith only [h, quad, prod, price, extra, slack, pos, s.zp, s.zN]

private theorem column_hit {x y : ℝ} {j : ℕ} (top : y ≤ s.D + s.q * x)
    (hy : y ≤ 2 * s.N) (below : (j + 1 : ℝ) * s.g - s.z ≤ y - s.p * x)
    (band : x - s.z * y ∈ Icc (s.W - j - 1) (s.W - j)) (hy0 : 0 ≤ y) :
    s.column j x y := by
  refine ⟨band, ?_, ?_⟩
  · have left : s.W - j - 1 ≤ x := by linarith [band.1, mul_nonneg s.hz.le hy0]
    unfold base
    linarith only [mul_le_mul_of_nonneg_left left s.hp.le, below]
  · have right : x ≤ s.W - j + 2 := by
      linarith only [band.2, s.zN, mul_le_mul_of_nonneg_left hy s.hz.le]
    have ht := top.trans (add_le_add_right (mul_le_mul_of_nonneg_left right s.hq.le) _)
    have zr := mul_le_mul_of_nonneg_left s.small s.hz.le
    unfold base g W
    unfold D W at ht
    rw [show s.q = s.p - s.z by unfold p; ring] at ht
    linarith only [ht, zr, s.Nz, s.slack, s.zp, s.hp]

/-- Split along a sloping cut. The two triangular counts add to exactly `N²`. -/
theorem lower_cost : Build s.angles ((s.N : ℝ) ^ 2) s.lower := by
  refine (s.array_cost.union s.columns_cost).mono (le_of_eq (by ring)) ?_
  rintro x y ⟨hx, right, bottom, top⟩
  have xy : x ≤ s.N + 3 := by
    apply s.wall right
    have le := mul_le_mul_of_nonneg_right s.qp hx
    unfold D at top
    linarith only [top, le, s.RN, s.large, s.hr]
  have hy : y ≤ 2 * s.N := by
    unfold D at top
    have small : s.q ≤ 1 / 80 := s.qp.trans s.p_small
    linarith only [top, mul_le_mul_of_nonneg_right small hx, xy, s.large, s.hr]
  have y0 := (mul_nonneg s.hp.le hx).trans bottom
  have cap : y - s.p * x + s.z ≤ s.N * s.g := by
    unfold D at top
    unfold g
    linarith only [top, mul_le_mul_of_nonneg_right s.qp hx, s.slack, s.zp, s.Nz, s.hp]
  obtain ⟨i, lo, high⟩ := grid_interval s.hN (x := (y - s.p * x + s.z) / s.g)
    ⟨div_nonneg (add_nonneg (sub_nonneg.mpr bottom) s.hz.le) s.hg.le,
      (div_le_iff₀ s.hg).mpr cap⟩
  have cut : y - s.p * x ≤ (i.val + 1 : ℝ) * s.g - s.z :=
    by linarith only [(div_le_iff₀ s.hg).mp high]
  by_cases side : x - s.z * y ≤ s.W - i.val
  · exact Or.inl (s.array_hit i.isLt hx bottom cut (s.reaches i.isLt side hy cut))
  right
  let j := ⌊s.W - (x - s.z * y)⌋₊
  have pos : 0 ≤ s.W - (x - s.z * y) := by linarith only [right]
  have ji : j < i.val := (Nat.floor_lt pos).mpr (by linarith only [side])
  refine ⟨j, by have := i.isLt; omega, s.column_hit top hy ?_ ?_ y0⟩
  · have le : (j : ℝ) + 1 ≤ i.val := by exact_mod_cast ji
    linarith only [mul_le_mul_of_nonneg_right le s.hg.le, (le_div_iff₀ s.hg).mp lo]
  · have h₁ : (j : ℝ) ≤ s.W - (x - s.z * y) := Nat.floor_le pos
    have h₂ : s.W - (x - s.z * y) < j + 1 := Nat.lt_floor_add_one _
    constructor <;> linarith

end Scale

end SquarePacking.SquareCovering.Construction
