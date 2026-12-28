module

public import SquarePacking.Covering.Sparse.Bands
public import SquarePacking.Covering.Bounded

/-! # A uniform saving bound from finitely many tilted tests

The analytic input quantifies over arbitrary finite sets of sine
magnitudes. It uses the same cut, partition and first moments as the
interval proof. The choice of levels and both discrete discrepancy
estimates are proved separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Sparse

/-- Weighted estimates of the manuscript. Eleven successive depths in
ratio 512 at least double the 94th root of the depth. Group them,
allowing four bands per depth. Keep the actual upper scale bound. -/
def Estimates (A : ℝ) : Prop :=
  ∀ (S : Finset ℝ) (Θ : Set Real.Angle), 0 ∈ Θ →
    (∀ s ∈ S, 0 < s ∧ s ≤ 1 / 2) → (∀ s ∈ S, positive s ∈ Θ ∧ negative s ∈ Θ) →
    ∀ (a b c d D R : ℝ) (μ : Measure Point), IsFiniteMeasure μ →
      ComparableSides (max (b - a) (d - c)) (b - a) (d - c) →
      TestsOn (box a b c d) Θ μ → μ.real (box a b c d) ≤ (b - a) * (d - c) →
      1 ≤ D → InteriorBound a b c d D μ → 2 ≤ R →
      ∃ (n : ℕ) (p : ℕ → Fin 44 → ℝ) (ν : ℕ → Fin 44 → Measure ℝ),
        (∀ i < n, ∀ j, R * 2 ^ i ≤ p i j) ∧
        (∀ i < n, ∀ j, p i j ^ 94 ≤ max (b - a) (d - c)) ∧
        (∀ i < n, ∀ j, Band S A D (p i j) (ν i j)) ∧
        (b - a) * (d - c) - μ.real (box a b c d) ≤
          A * R ^ 94 + ∑ i ∈ Finset.range n, ∑ j, discrepancy (ν i j)

/-- The coefficient A in the analytic estimates has not been evaluated. -/
def ceiling (A : ℝ) := 2 * (A * (69521760 * A ^ 2) ^ 94) + 1

variable {A : ℝ}

theorem ceiling_ge_one (ha : 1 ≤ A) : 1 ≤ ceiling A := by
  unfold ceiling
  exact le_add_of_nonneg_left (by positivity)

theorem worst_le (ha : 1 ≤ A) (est : Estimates A) (N : ℕ) :
    worst N (withUpright (angles N)) ≤ ceiling A := by
  let R := 69521760 * A ^ 2
  have hr : 2 ≤ R := by unfold R; nlinarith
  unfold ceiling
  apply absorb (by positivity)
  intro a b c d D μ fin side cov light hd sub
  obtain ⟨n, p, ν, size, top, bands, cut⟩ :=
    est (sines N) (withUpright (angles N)) (.inl rfl)
      (fun _ h => sines_range h) (fun _ h => both_signs h) a b c d D R μ fin
      { side with width_le := le_max_left _ _, height_le := le_max_right _ _ }
      cov light hd sub hr
  have sum := sum_discrepancies (B := 395010 * A ^ 2 * D) hr (by positivity) n p ν size
    (fun i hi j ge => ((bands i hi j).bound ha hd ge
      ((top i hi j).trans (max_le side.width_le side.height_le))).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)))
  have half : 2 * ((44 : ℕ) : ℝ) * (395010 * A ^ 2 * D) / R = D / 2 := by
    unfold R
    push_cast
    field_simp
    ring
  rw [half] at sum
  exact cut.trans (add_le_add_right sum _)

/-- Every real side at the same horizon uses the very same list. -/
theorem simultaneous (ha : 1 ≤ A) (est : Estimates A) {N : ℕ} {L : ℝ}
    (pos : 0 < L) (le : L ≤ N) :
    saving L (withUpright (angles N)) ≤ ceiling A :=
  (saving_le_worst pos le _).trans (worst_le ha est N)

theorem fractional (ha : 1 ≤ A) (est : Estimates A) {N : ℕ} {L ε : ℝ}
    (pos : 0 < L) (le : L ≤ N) (he : 0 < ε) :
    ∃ w ∈ weights L (withUpright (angles N)), L ^ 2 - ceiling A - ε < w := by
  obtain ⟨w, hw, gt⟩ := exists_near_capacity pos.le (withUpright (angles N)) he
  have h := simultaneous ha est pos le
  unfold saving at h
  exact ⟨w, hw, by linarith⟩

theorem rectangle (ha : 1 ≤ A) (est : Estimates A) {N : ℕ}
    {a b c d : ℝ} {μ : Measure Point} [IsFiniteMeasure μ]
    (side : ComparableSides N (b - a) (d - c))
    (cov : TestsOn (box a b c d) (withUpright (angles N)) μ) :
    (b - a) * (d - c) - μ.real (box a b c d) ≤ ceiling A :=
  (loss_le_worst side cov).trans (worst_le ha est N)

end SquarePacking.Covering.Sparse
