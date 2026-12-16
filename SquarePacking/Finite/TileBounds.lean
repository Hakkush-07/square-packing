module

public import SquarePacking.Finite.Measure
import Mathlib.Tactic.LinearCombination

/-! # Axis bounds for squares of arbitrary orientation -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Finite

private theorem rotation_sq (q : UnitSquare) (p : Point) :
    (q.coord p).1 ^ 2 + (q.coord p).2 ^ 2 =
      (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 := by
  unfold UnitSquare.coord
  linear_combination ((p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2) *
    Real.sin_sq_add_cos_sq q.angle

/-- The distance from the center in either coordinate is at most the half-diagonal. -/
theorem offset_le_half_diagonal {q : UnitSquare} {p : Point} (hp : p ∈ q.closedTile) :
    |p.1 - q.center.1| ≤ √2 / 2 ∧ |p.2 - q.center.2| ≤ √2 / 2 := by
  obtain ⟨⟨hu₀, hu₁⟩, ⟨hv₀, hv₁⟩⟩ := hp
  have hr : (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 ≤ 1 / 2 := by
    rw [← rotation_sq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu₀) (sub_nonneg.mpr hu₁),
      mul_nonneg (sub_nonneg.mpr hv₀) (sub_nonneg.mpr hv₁)]
  have hs : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor <;> rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, hs]
  · linarith [sq_nonneg (p.2 - q.center.2)]
  · linarith [sq_nonneg (p.1 - q.center.1)]

/-- Rational upper bound for the half-diagonal. -/
theorem offset_lt {q : UnitSquare} {p : Point} (hp : p ∈ q.closedTile) :
    |p.1 - q.center.1| < 709 / 1000 ∧ |p.2 - q.center.2| < 709 / 1000 := by
  have bound : √2 / 2 < (709 / 1000 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  obtain ⟨hx, hy⟩ := offset_le_half_diagonal hp
  exact ⟨hx.trans_lt bound, hy.trans_lt bound⟩

/-- The closed disk of radius one half is contained at every orientation. -/
theorem mem_of_sq_le {q : UnitSquare} {p : Point}
    (hp : (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 ≤ 1 / 4) :
    p ∈ q.closedTile := by
  rw [← rotation_sq] at hp
  have h₁ : |(q.coord p).1| ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_abs]
    linarith [sq_nonneg (q.coord p).2]
  have h₂ : |(q.coord p).2| ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_abs]
    linarith [sq_nonneg (q.coord p).1]
  exact ⟨abs_le.mp h₁, abs_le.mp h₂⟩

private theorem mem_of_sq_lt {q : UnitSquare} {p : Point}
    (hp : (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 < 1 / 4) :
    p ∈ q.openTile := by
  rw [← rotation_sq] at hp
  have h₁ : |(q.coord p).1| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_abs]
    linarith [sq_nonneg (q.coord p).2]
  have h₂ : |(q.coord p).2| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_abs]
    linarith [sq_nonneg (q.coord p).1]
  exact ⟨abs_lt.mp h₁, abs_lt.mp h₂⟩

theorem center_range {q : UnitSquare} {a b : ℝ} (hq : q.closedTile ⊆ rect a b) :
    q.center.1 ∈ Icc (1/2) (a-1/2) ∧ q.center.2 ∈ Icc (1/2) (b-1/2) := by
  have atX (t : ℝ) (ht : t ^ 2 ≤ 1 / 4) : q.center.1 + t ∈ Icc 0 a :=
    (hq (show (q.center.1 + t, q.center.2) ∈ q.closedTile from
      mem_of_sq_le (by simpa using ht))).1
  have atY (t : ℝ) (ht : t ^ 2 ≤ 1 / 4) : q.center.2 + t ∈ Icc 0 b :=
    (hq (show (q.center.1, q.center.2 + t) ∈ q.closedTile from
      mem_of_sq_le (by simpa using ht))).2
  constructor <;> constructor
  · linarith [(atX (-1/2) (by norm_num)).1]
  · linarith [(atX (1/2) (by norm_num)).2]
  · linarith [(atY (-1/2) (by norm_num)).1]
  · linarith [(atY (1/2) (by norm_num)).2]

/-- Otherwise the midpoint belongs to both open inscribed disks. -/
theorem center_separation {q r : UnitSquare} (h : Disjoint q.openTile r.openTile) :
    1 ≤ (q.center.1 - r.center.1) ^ 2 + (q.center.2 - r.center.2) ^ 2 := by
  by_contra! ht
  let p := ((q.center.1 + r.center.1) / 2, (q.center.2 + r.center.2) / 2)
  have hq : p ∈ q.openTile := mem_of_sq_lt (by dsimp [p]; linarith only [ht])
  have hr : p ∈ r.openTile := mem_of_sq_lt (by dsimp [p]; linarith only [ht])
  exact disjoint_left.mp h hq hr

end SquarePacking.Finite
