module

public import SquarePacking.Deficiency.OrderedCover.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cutoffs and the uniform error in the ordered covering

For E = c k^(3/8), the two cutoffs have orders k^(-3/96) and
k^(-30/96). Both exceed the cutoff floor k^(-48/96) eventually. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

open Ordered

theorem loss_eq (D : ℝ) (k : ℕ) (B K : ℝ) :
    loss D k B K = D * (B * (k : ℝ) ^ (-1 / 96 : ℝ) + K * (k : ℝ) ^ (-5 / 8 : ℝ)) := by
  norm_num [loss, power]

theorem loss_small (D B K : ℝ) {τ : ℝ} (pt : 0 < τ) :
    ∀ᶠ k in atTop, loss D k B K ≤ τ := by
  have h := ((Rate.base (-1)).scale B).add (((Rate.base (-60)).scale K).relax (-1) (by decide))
  exact (h.scale D).vanishes (by decide) pt

theorem cutoffs {c : ℝ} (pc : 0 < c) :
    ∀ᶠ k in atTop,
      let δ := allowance c k ^ (-1 / 12 : ℝ)
      let ν := allowance c k ^ (-5 / 6 : ℝ)
      0 < δ ∧ δ ≤ Real.pi / 8 ∧ power (-48) k ≤ ν ∧ ν ≤ δ := by
  have pd := Real.rpow_pos_of_pos pc (-1 / 12 : ℝ)
  have pv := Real.rpow_pos_of_pos pc (-5 / 6 : ℝ)
  have d := (Rate.base (-3)).scale (c ^ (-1 / 12 : ℝ))
  have v := (Rate.base (-30)).scale (c ^ (-5 / 6 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    d.vanishes (by decide) (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 8)),
    (Rate.base (-48)).small (-30) (by decide) pv,
    v.small (-3) (by decide) pd] with k hk sd floor order
  have eqd : allowance c k ^ (-1 / 12 : ℝ) = c ^ (-1 / 12 : ℝ) * power (-3) k := by
    rw [allowance, Real.mul_rpow pc.le (power_pos _ hk).le]
    unfold power
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have eqv : allowance c k ^ (-5 / 6 : ℝ) = c ^ (-5 / 6 : ℝ) * power (-30) k := by
    rw [allowance, Real.mul_rpow pc.le (power_pos _ hk).le]
    unfold power
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  simp only [eqd, eqv]
  exact ⟨mul_pos pd (power_pos _ hk), sd, floor, order⟩

/-- For each retained physical line the cut precedes the test. Both
subintervals cover a period up to the same tolerance τ. -/
def PassagesOn (line : Line) (n k : ℕ) (E ε τ B K : ℝ) : Prop :=
  let δ := E ^ (-1 / 12 : ℝ)
  let ν := E ^ (-5 / 6 : ℝ)
  ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * k) ∧
    ∀ y ∈ Icc (0 : ℝ) k, y ∉ U → ∃ j ≤ n, ∀ f : ℝ → ℝ, Test f B K →
      (∫ z in (0 : ℝ)..1, f z) - τ ≤ min (line δ ν y f 0 j) (line δ ν y f j n)

abbrev Passages (line : Line) (k : ℕ) := PassagesOn line k k

theorem Covers.passages {line : Line} {k : ℕ} {E ε τ B K D : ℝ}
    (h : Covers line k ε (loss D k))
    (cuts : let δ := E ^ (-1 / 12 : ℝ)
            let ν := E ^ (-5 / 6 : ℝ)
            0 < δ ∧ δ ≤ Real.pi / 8 ∧ power (-48) k ≤ ν ∧ ν ≤ δ)
    (bound : loss D k B K ≤ τ) : Passages line k E ε τ B K := by
  obtain ⟨U, mu, size, lines⟩ := h
  obtain ⟨pd, sd, floor, order⟩ := cuts
  refine ⟨U, mu, size, ?_⟩
  intro y hy good
  obtain ⟨j, hj, split⟩ := lines y hy good
  exact ⟨j, hj, fun f test => (sub_le_sub_left bound _).trans (split pd sd floor order test)⟩

end SquarePacking.Deficiency.OrderedCover
