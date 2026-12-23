module

public import SquarePacking.Finite.Goebel.Ring.Slice
import Mathlib.Tactic.Linarith

/-! # Local estimates for the marks in the Göbel ring

Coordinates are relative to the relevant edge or corner. The separation
and slice hypotheses are stated explicitly in the projection lemmas.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Ring

/-- Bound on either projection along a flat boundary. -/
theorem flat {p r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    p * (1 - (p + r) / 2) + 3 * r / 8 ≤ 1 / 2 := by
  rcases le_total (3 / 4) p with h | h
  · nlinarith [sq_nonneg (1 - p), mul_nonneg hr (sub_nonneg.mpr h)]
  · nlinarith [sq_nonneg (p - 1 / 2),
      mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h)]

/-- For a square outside the two forbidden quadrants, the separating-axis
alternatives force both projections of the missing cell's inward vertex. -/
theorem missing_cell {u z c s : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2)
    (z0 : 0 ≤ z) (z1 : z ≤ 1 / 2) (hs : 0 ≤ s) (sc : s ≤ c) (unit : c ^ 2 + s ^ 2 = 1)
    (left : (c + s - 1) / 2 < u ∨ 1 / 2 < c * (u + 1 / 2) + s * (z - 1 / 2))
    (below : (c + s - 1) / 2 < z ∨ 1 / 2 < c * (u - 1 / 2) + s * (z + 1 / 2)) :
    |c * (1 / 2 - u) + s * (1 / 2 - z)| ≤ 1 / 2 ∧ |-s * (1 / 2 - u) + c * (1 / 2 - z)| ≤ 1 / 2 := by
  have hc := hs.trans sc
  have cu : c ≤ 1 := by nlinarith [sq_nonneg s]
  have su := sc.trans cu
  have hz : (c + s - 1) / 2 < z := by
    rcases below with h | h
    · exact h
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hs, mul_le_mul_of_nonneg_left u1 hc]
  have bound : (c + s - 1) / 2 ≤ c * u + s * z := by
    rcases left with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h.le hc, mul_le_mul_of_nonneg_left hz.le hs,
        sq_nonneg (c + s - 1)]
    · linarith
  have p := mul_nonneg hc (sub_nonneg.mpr u1)
  have q := mul_nonneg hs (sub_nonneg.mpr z1)
  have f := mul_nonneg hs (sub_nonneg.mpr u1)
  have g := mul_nonneg hc (sub_nonneg.mpr z1)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [mul_nonneg hs u0, mul_nonneg hc z0]

/-- When the nearest endpoint was deleted, either the previous mark or the
depth - one midpoint mark is close enough for the wall or disk test. -/
theorem endpoint {z y z₀ : ℝ} (hz : 0 ≤ z) (hy : 1 / 2 < y) (band : y + z ≤ 1 / 2 + z₀)
    (cap : z₀ ≤ 3 / 4) :
    (y ≤ 1 ∧ |z - z₀| ≤ 3 / 8) ∨
      3 / 8 < z₀ ∧ ((y ≤ 1 ∧ z ≤ 3 / 8) ∨ z ^ 2 + (y - 1) ^ 2 ≤ 1 / 4) := by
  by_cases h : z₀ ≤ 3 / 8
  · exact .inl ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  by_cases h' : y ≤ 1
  · by_cases h'' : z ≤ 3 / 8
    · exact .inr ⟨lt_of_not_ge h, .inl ⟨h', h''⟩⟩
    · exact .inl ⟨h', abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine .inr ⟨lt_of_not_ge h, .inr ?_⟩
  have a : z ≤ 1 / 4 := by linarith
  have b : y - 1 ≤ 1 / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left a hz, mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ y - 1)]

/-- The inscribed disk covers the diagonal point for nonnegative small offsets. -/
theorem corner_disk {X Y : ℝ} (h : ρ / 2 < X) (hx : X < 1 - ρ / 2) (hy : 0 ≤ Y) (k : Y ≤ ρ / 2) :
    (X - 1 / 5) ^ 2 + (Y - 1 / 5) ^ 2 < 1 / 4 := by
  have a : 0 < X - 1 / 5 := by linarith [rho_bounds.1]
  have b : X - 1 / 5 < 9 / 20 := by linarith [rho_bounds.1]
  nlinarith [mul_lt_mul_of_pos_right b a, mul_le_mul_of_nonneg_right
    (show Y ≤ 2 / 5 by linarith [rho_bounds.2]) hy]

/-- A negative tangential offset is bounded by the left-edge test and a
short mark-free slice. Both projections to the diagonal point are small. -/
theorem corner_slice {X m c s : ℝ} (hx : 1 / 2 < X) (hx' : X < 1 - ρ / 2)
    (hm : 0 < m) (hs : 0 < s) (sc : s ≤ c) (unit : c ^ 2 + s ^ 2 = 1)
    (edge : 1 / 2 + s * m < c * X) (free : MarkFree X c s) :
    m < ρ - 1 / 2 ∧ |-c * (X - 1 / 5) + s * (m + 1 / 5)| ≤ 1 / 2 ∧
      |s * (X - 1 / 5) + c * (m + 1 / 5)| ≤ 1 / 2 := by
  have slice := short_slice hx' hs sc unit free
  have hc := hs.trans_le sc
  have cu : c ≤ 1 := by nlinarith [sq_nonneg s]
  have su := sc.trans cu
  have lo := rho_bounds.1
  have hi := rho_bounds.2
  have bound : m < ρ * c ^ 2 - c / 2 := by
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [edge, mul_lt_mul_of_pos_left slice hc, sq_nonneg (1 - c)]
  have sm : m < ρ - 1 / 2 := by
    have pos : 0 ≤ ρ * (1 + c) - 1 / 2 := by nlinarith only [lo, hc]
    linarith only [bound, mul_nonneg (sub_nonneg.mpr cu) pos]
  have a : 0 < X - 1 / 5 := by linarith
  have b : 0 < m + 1 / 5 := by linarith
  have ca := mul_pos hc a
  have sb := mul_pos hs b
  refine ⟨sm, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [sb, hx', lo, mul_le_mul_of_nonneg_right cu a.le]
  · linarith only [ca, sm, hi, mul_le_mul_of_nonneg_right su b.le]
  · linarith only [mul_pos hs a, mul_pos hc b]
  · have hu : s + c ≤ 2 * ρ := by
      nlinarith only [sq_nonneg (c - s), rho_sq, lo, unit]
    have mono := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 4 / 5 - (2 * ρ + (s + c)) / 4 by linarith)
    have coeff := mul_nonneg (sub_nonneg.mpr cu) (show 0 ≤ ρ - 3 / 5 by linarith)
    have eq := congrArg (fun t : ℝ => ρ * c * t) unit
    linarith only [mul_lt_mul_of_pos_left slice hs, mul_lt_mul_of_pos_left bound hc,
      unit, eq, mono, coeff, rho_sq, hi]

/-- If a centre has both offsets above w, its inscribed disk excludes
every other unmarked centre at this same corner, in either order of axes. -/
theorem corner_close {x y u v : ℝ} (h : ρ / 2 < x) (k : ρ / 2 < y)
    (a : x < 1 - ρ / 2) (b : y < 1 - ρ / 2) (c : ρ / 2 < u) (d : 1 / 2 - ρ < v)
    (e : u < 1 - ρ / 2) (f : v < 1 - ρ / 2) :
    (x - u) ^ 2 + (y - v) ^ 2 < 1 := by
  have r := rho_bounds
  have dx := mul_pos (show 0 < 3 / 10 - (x - u) by linarith) (show 0 < 3 / 10 + (x - u) by linarith)
  have dy := mul_pos (show 0 < 9 / 10 - (y - v) by linarith) (show 0 < 9 / 10 + (y - v) by linarith)
  linarith

end SquarePacking.Goebel.Ring
