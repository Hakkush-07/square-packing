module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # The two planar sections used in the diagonal prism tests

The four signed, ordered tests count with multiplicity even when coordinates
are equal. The saving from twelve to eleven is needed on one boundary stratum.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.SideThree.Prism

/-- The unit square at 45 degrees, centred at (0.79, 0). -/
def diamond (x z : ℝ) : Prop := |x - 0.79| + |z| ≤ √2 / 2

/-- A second unit square with a rational rotation and centre (0.771, 0.03). -/
def tilted (x z : ℝ) : Prop :=
  |(2211 / 2789) * (x - 0.771) - (1700 / 2789) * (z - 0.03)| ≤ 1 / 2 ∧
  |(1700 / 2789) * (x - 0.771) + (2211 / 2789) * (z - 0.03)| ≤ 1 / 2

private theorem tilted_bounds {x z : ℝ} (h : tilted x z) :
    0 < x + z ∧ -0.052 < x - z ∧
    (0.5 ≤ z → 0.501 < x ∧ x < 0.981) ∧ (z ≤ -0.5 → 0.640 < x ∧ x < 0.995) := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
  constructor
  · linarith
  refine ⟨by linarith, fun hz => ⟨by linarith, by linarith⟩, fun hz => ⟨by linarith, by linarith⟩⟩

private theorem diamond_gap {x z : ℝ} (h : diamond x z) : |z| + 0.08 < x := by
  have root : √(2 : ℝ) < 1.42 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold diamond at h
  linarith [neg_le_abs (x - 0.79)]

def hit (P : Prop) : ℕ := by classical exact if P then 1 else 0

private theorem hit_le (P : Prop) : hit P ≤ 1 := by
  classical
  unfold hit
  split <;> decide

private theorem hit_miss {P : Prop} (h : ¬ P) : hit P = 0 := by classical simp [hit, h]

/-- The four tests for an unordered coordinate pair in either prism. -/
def tests (D : ℝ → ℝ → Prop) (u v : ℝ) : ℕ :=
  hit (D u v) + hit (D u (-v)) + hit (D v u) + hit (D v (-u))

private theorem diamond_tests_eq {u v : ℝ} (h : v ≤ u) :
    tests diamond u v = hit (diamond u v) + hit (diamond u (-v)) := by
  have hp : ¬ diamond v u := fun hv => by linarith [diamond_gap hv, le_abs_self u]
  have hn : ¬ diamond v (-u) := fun hv => by
    have := diamond_gap hv
    rw [abs_neg] at this
    linarith [le_abs_self u]
  simp [tests, hit_miss hp, hit_miss hn]

theorem diamond_tests_le_two {u v : ℝ} (h : v ≤ u) : tests diamond u v ≤ 2 := by
  rw [diamond_tests_eq h]
  exact Nat.add_le_add (hit_le _) (hit_le _)

private theorem tilted_last_misses {u v : ℝ} (h : v ≤ u) : ¬ tilted v (-u) :=
  fun hv => by linarith [(tilted_bounds hv).1]

private theorem incompatible {u v : ℝ} (h : tilted u (-v)) : ¬ tilted v u := by
  intro h'
  linarith [(abs_le.mp h.2).1, (abs_le.mp h'.1).1]

theorem tilted_tests_le_two {u v : ℝ} (h : v ≤ u) : tests tilted u v ≤ 2 := by
  unfold tests
  rw [hit_miss (tilted_last_misses h)]
  by_cases hn : tilted u (-v)
  · simp only [hit_miss (incompatible hn), Nat.add_zero]
    exact Nat.add_le_add (hit_le _) (hit_le _)
  · simp only [hit_miss hn, Nat.add_zero]
    exact Nat.add_le_add (hit_le _) (hit_le _)

/-- At a point with sorted magnitudes X ≥ Y > 1/2 = Z, the six counts
from the three unordered pairs and two squares cannot all equal two. -/
theorem eleven_tests {X Y : ℝ} (hXY : Y ≤ X) (hY : 1 / 2 < Y) :
    tests diamond X Y + tests diamond X (1 / 2) + tests diamond Y (1 / 2) +
    tests tilted X Y + tests tilted X (1 / 2) + tests tilted Y (1 / 2) ≤ 11 := by
  have hX := hY.le.trans hXY
  have d₁ := diamond_tests_le_two hXY
  have d₂ := diamond_tests_le_two hX
  have d₃ := diamond_tests_le_two hY.le
  have t₁ := tilted_tests_le_two hXY
  have t₂ := tilted_tests_le_two hX
  have t₃ := tilted_tests_le_two hY.le
  by_contra! fail
  have fullD : tests diamond X Y = 2 := by omega
  have fullT : tests tilted X Y = 2 := by omega
  have gap : Y + 0.08 < X := by
    by_contra! h
    have miss : ¬ diamond X Y := fun hv => by linarith [diamond_gap hv, le_abs_self Y]
    rw [diamond_tests_eq hXY, hit_miss miss] at fullD
    have hb := hit_le (diamond X (-Y))
    omega
  have swapMiss : ¬ tilted Y X := fun hv => by linarith [(tilted_bounds hv).2.1]
  simp only [tests, hit_miss swapMiss, hit_miss (tilted_last_misses hXY), Nat.add_zero] at fullT
  have both : tilted X Y ∧ tilted X (-Y) := by
    constructor
    · by_contra h
      rw [hit_miss h] at fullT
      have hb := hit_le (tilted X (-Y))
      omega
    · by_contra h
      rw [hit_miss h] at fullT
      have hb := hit_le (tilted X Y)
      omega
  have small : Y < 0.631 := by linarith [(abs_le.mp both.1.2).2, (abs_le.mp both.2.2).1]
  have miss₁ : ¬ tilted Y (-(1 / 2)) := fun hv => by
    linarith [((tilted_bounds hv).2.2.2 (by norm_num)).1]
  have miss₂ : ¬ tilted (1 / 2) Y := fun hv => by
    linarith [((tilted_bounds hv).2.2.1 (by linarith)).1]
  have last : tests tilted Y (1 / 2) ≤ 1 := by
    simp only [tests, hit_miss miss₁, hit_miss miss₂, hit_miss (tilted_last_misses hY.le),
      Nat.add_zero]
    exact hit_le _
  omega

end SquarePacking.Piercing.SideThree.Prism
