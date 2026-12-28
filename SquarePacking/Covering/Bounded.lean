module

public import SquarePacking.Covering.Bands
public import SquarePacking.Covering.Rectangles
public import SquarePacking.Covering.Duality

/-! # Absorbing the unknown rectangle loss

The hypothesis below isolates the analytic input from weighted tile tests
and the decomposition of the two cuts. It takes an interior rectangle
estimate with parameter D. The proof supplies that estimate with the
unknown worst loss itself, then absorbs its contribution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering

def InteriorBound (a b c d D : ℝ) (μ : Measure Point) : Prop :=
  ∀ x X y Y r : ℝ, 0 < r → a + r ≤ x → X + r ≤ b → c + r ≤ y → Y + r ≤ d →
    x ≤ X → y ≤ Y →
    μ.real (Icc x X ×ˢ Icc y Y) - (X - x) * (Y - y) ≤
      4 * (max (b - a) (d - c) / r) * (D - 1)

/-- Analytic input. Four terms at each depth account for the two axes
and the two ends. Unused terms can be zero. R is the ninth root of the
cutoff depth. The constants must be uniform in R, D and the board. -/
def BandEstimates (Θ : Set Real.Angle) (A : ℝ) : Prop :=
  ∀ (a b c d D R : ℝ) (μ : Measure Point), IsFiniteMeasure μ →
    ComparableSides (max (b - a) (d - c)) (b - a) (d - c) →
    TestsOn (box a b c d) Θ μ → μ.real (box a b c d) ≤ (b - a) * (d - c) →
    1 ≤ D → InteriorBound a b c d D μ → 2 ≤ R →
    ∃ (n : ℕ) (scale : ℕ → Fin 4 → ℝ) (ν : ℕ → Fin 4 → Measure ℝ),
      (∀ i < n, ∀ j, R * 2 ^ i ≤ scale i j) ∧
      (∀ i < n, ∀ j, Band A D (scale i j) (ν i j)) ∧
      (b - a) * (d - c) - μ.real (box a b c d) ≤
        A * R ^ 9 + ∑ i ∈ Finset.range n, ∑ j, discrepancy (ν i j)

variable {Θ : Set Real.Angle} {A : ℝ}

/-- Reduce a uniform bound to a saving estimate that may use the
interior rectangle inequality. The coefficient 1/2 is absorbed here. -/
theorem absorb {N B : ℝ} (hb : 0 ≤ B)
    (cut : ∀ (a b c d D : ℝ) (μ : Measure Point), IsFiniteMeasure μ →
      ComparableSides N (b - a) (d - c) →
      TestsOn (box a b c d) Θ μ → μ.real (box a b c d) ≤ (b - a) * (d - c) →
      1 ≤ D → InteriorBound a b c d D μ →
      (b - a) * (d - c) - μ.real (box a b c d) ≤ B + D / 2) :
    worst N Θ ≤ 2 * B + 1 := by
  let D := 1 + worst N Θ
  have hd : 1 ≤ D := le_add_of_nonneg_right (worst_nonneg _ _)
  have recBound : worst N Θ ≤ B + D / 2 := by
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    rintro _ (rfl | ⟨a, b, c, d, μ, fin, side, cov, rfl⟩)
    · positivity
    by_cases light : μ.real (box a b c d) ≤ (b - a) * (d - c)
    · have sub : InteriorBound a b c d D μ := by
        intro x X y Y r rpos l u bot top xx yy
        rw [show D - 1 = worst N Θ by unfold D; ring]
        exact interior_excess cov light rpos (le_max_left _ _) (le_max_right _ _)
          (max_le side.width_le side.height_le) l u bot top xx yy
      exact cut a b c d D μ fin side cov light hd sub
    exact (sub_nonpos.mpr (le_of_not_ge light)).trans (by positivity)
  unfold D at recBound
  linarith

theorem worst_le_of_bands (ha : 1 ≤ A) (tests : BandEstimates Θ A) (N : ℝ) :
    worst N Θ ≤ 2 * A * (9936 * A ^ 2) ^ 9 + 1 := by
  let R := 9936 * A ^ 2
  have hr : 2 ≤ R := by unfold R; nlinarith
  rw [mul_assoc]
  apply absorb (by positivity)
  intro a b c d D μ fin side cov light hd sub
  obtain ⟨n, p, ν, size, bands, cut⟩ := tests a b c d D R μ fin
    { side with width_le := le_max_left _ _, height_le := le_max_right _ _ }
    cov light hd sub hr
  have sum := sum_bands ha hd hr n p ν size bands
  have half : 4968 * A ^ 2 * D / R = D / 2 := by unfold R; field_simp; ring
  rw [half] at sum
  exact cut.trans (by gcongr)

/-- Conditional only on the weighted estimates in the manuscript.
The same constant works for every positive real side. -/
theorem bounded_of_bands (ha : 1 ≤ A) (tests : BandEstimates Θ A)
    {L : ℝ} (hl : 0 < L) :
    saving L Θ ≤ 2 * A * (9936 * A ^ 2) ^ 9 + 1 :=
  (saving_le_worst hl le_rfl Θ).trans (worst_le_of_bands ha tests L)

/-- On an arbitrary open rectangle the cost scales with its aspect ratio. -/
theorem rectangle_of_bands (ha : 1 ≤ A) (tests : BandEstimates Θ A)
    {a b c d : ℝ} {μ : Measure Point} [IsFiniteMeasure μ]
    (cov : TestsOn (box a b c d) Θ μ) (w : a < b) (h : c < d) :
    (b - a) * (d - c) - μ.real (box a b c d) ≤
      max (b - a) (d - c) / min (b - a) (d - c) * (2 * A * (9936 * A ^ 2) ^ 9 + 1) := by
  have pos := lt_min (sub_pos.mpr w) (sub_pos.mpr h)
  have le := strip_loss cov pos (min_le_left _ _) (min_le_right _ _)
    (le_max_left _ _) (le_max_right _ _) le_rfl
  exact le.trans (mul_le_mul_of_nonneg_left (worst_le_of_bands ha tests _)
    (div_nonneg (le_max_of_le_left (sub_nonneg.mpr w.le)) pos.le))

/-- Keep the approximation allowance on the finite packing side. -/
theorem fractional_of_bands (ha : 1 ≤ A) (tests : BandEstimates Θ A)
    {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) :
    ∃ w ∈ weights L Θ, L ^ 2 - (2 * A * (9936 * A ^ 2) ^ 9 + 1) - ε < w := by
  obtain ⟨w, hw, gt⟩ := exists_near_capacity hl.le Θ he
  have h := bounded_of_bands ha tests hl
  unfold saving at h
  exact ⟨w, hw, by linarith⟩

end SquarePacking.Covering
