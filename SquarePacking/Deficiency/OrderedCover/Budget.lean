module

public import SquarePacking.Deficiency.OrderedCover.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Numerical hypotheses for using the tent on the whole block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open StripCover Ordered

/-- The window is fixed once h is chosen. The split, test and tilt
cutoff play no part in these scalar conditions. -/
structure Conditions (D : Totals) (k h : ℕ) (E c₀ p t κ γ : ℝ) : Prop where
  weight : 1 ≤ h * D.H
  cost : D.s + 3 * (h + 4) * (D.Q + 2 * D.sumErr) ≤ h / 8
  nt : 0 ≤ t
  tp : t ≤ p
  pp : 0 < p
  peak : p * E ^ (5 / 3 : ℝ) ≤ c₀
  nk : 0 ≤ κ
  sk : κ ≤ 1 / 2
  absorb : 6 * (D.H ^ 2 * (9 * D.s)) ≤ κ * t
  ng : 0 ≤ γ
  price : D.price k κ t ≤ γ * p

variable {n k h : ℕ} {P : Packing (Fin n) k k} {L : Layout k (h + h)}
  {τ r : ℕ → ℝ} {D : Totals} {E c₀ p t κ γ : ℝ}

theorem tent_controls (ph : 0 < h) (weight : 1 ≤ h * D.H)
    (bounds : ColumnPitch.Bounds L τ r D.Q D.T D.V D.J D.W)
    (m : L.m = 12 * D.s) (col : L.B = 9 * D.s) :
    Controls L τ r (tent h ph) D := by
  have hr : 0 < (h : ℝ) := by exact_mod_cast ph
  have ht : 1 / (h : ℝ) ≤ D.H := (div_le_iff₀ hr).mpr (by linarith)
  refine ⟨bounds, m, col, fun x => (tent_height h ph x).trans ht, ?_⟩
  rw [Nat.cast_add]
  change (h + (h : ℝ)) * (1 / (h : ℝ) ^ 2) ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left ht zero_le_two)
  field_simp
  ring_nf
  exact le_rfl

theorem Controls.budget {a : ℕ} (ph : 0 < h) (b : Controls L τ r (tent h ph) D)
    (ok : Conditions D k h E c₀ p t κ γ) (inside : a + h ≤ k)
    (holes : holeArea P (rows a h) ≤ D.s) :
    L.Budget P a h τ (tent h ph) c₀ E D.H p t κ γ := by
  refine ⟨b.height, ph, inside, ?_, ok.nt, ok.tp, ok.pp, ok.peak, ok.nk,
    by linarith [ok.sk], ?_, ok.ng, (b.price ok.nk ok.sk ok.nt).trans ok.price⟩
  · rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add holes (mul_le_mul_of_nonneg_left
      (add_le_add b.bounds.angles (mul_le_mul_of_nonneg_left b.sum_err zero_le_two))
      (by positivity))).trans ok.cost
  have hr : 0 < (h : ℝ) := by exact_mod_cast ph
  have le : 1 / (h : ℝ) ≤ D.H := (div_le_iff₀ hr).mpr (by linarith [ok.weight])
  have rate : (tent h ph).rate ≤ D.H ^ 2 := by
    simpa only [one_div, inv_pow, tent] using pow_le_pow_left₀ (by positivity) le 2
  apply le_trans _ ok.absorb
  rw [← b.columns]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rate L.nn) (by norm_num)

end SquarePacking.Deficiency.OrderedCover
