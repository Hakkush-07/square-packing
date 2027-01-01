module

public import SquarePacking.Deficiency.StripCover.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A witness for the clipped peak in the ordered covering theorem -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

private theorem small_payment {p C h X : ℝ} (hc : 0 < C) (hh : 1 ≤ h)
    (tiny : p * X ≤ 1 / (80 * C)) :
    2 * (2 * p) * (h + 4) * (C * X) ≤ h / 4 := by
  have b := (le_div_iff₀ (by positivity : 0 < 80 * C)).mp tiny
  linarith only [hh, mul_le_mul_of_nonneg_left b (show 0 ≤ h + 4 by linarith)]

/-- The lower bound for the clipped peak is a constant times E^(-5/3).
The loss test uses the area of the actual holes and one error per column. -/
theorem clipped_peak_on :
    ∃ c₀ > (0 : ℝ), ∀ {n k a h : ℕ} {P : Packing (Fin n) k k}
      {c : ℕ → Ordered.Arc} {col : Fin n → ℕ} {τ e : ℕ → ℝ} {E t p : ℝ},
      ShortOn P (stripTiles P a h) → 0 < h → a + h ≤ k → P.waste ≤ E →
      Columns P c a h col τ e →
      holeArea P (rows a h) + 3 * (h + 4) * (∑ j ∈ Finset.Ico 0 k, (τ j ^ 2 + 2 * e j)) ≤
        h / 8 →
      0 ≤ t → t ≤ p → 0 < p → p * E ^ (5 / 3 : ℝ) ≤ c₀ →
      ∃ j < k, p ≤ |(c (j + 1)).coeff t| := by
  obtain ⟨C, hc, peak⟩ := block_peak_on
  refine ⟨1 / (80 * C), by positivity, ?_⟩
  intro n k a h P c col τ e E t p strict ph inside he D cost nt tp pp bound
  have hh : 1 ≤ (h : ℝ) := by exact_mod_cast ph
  have nw := zero_le_one.trans (strict.1)
  have cmp := Real.rpow_le_rpow nw he (by norm_num : (0 : ℝ) ≤ 5 / 3)
  have pay := small_payment hc hh
    ((mul_le_mul_of_nonneg_left cmp pp.le).trans bound)
  by_contra! absent
  have cap (i) (hi : i ∈ stripTiles P a h) : (P.tile i).inclination ≤ 2 * p + e (col i) := by
    refine (D.fit i hi).trans (add_le_add ?_ le_rfl)
    have diff := abs_abs_sub_abs_le_abs_sub (Ordered.clip t (c (col i + 1)).tilt)
      (c (col i + 1)).tilt
    have close := diff.trans (Ordered.clip_shift nt _)
    have low := absent (col i) (D.index i hi)
    unfold Ordered.Arc.coeff at low
    linarith only [low, (abs_le.mp close).1, tp]
  have lower := peak P strict inside (e := fun i => e (col i))
    (fun i hi => (D.cap i hi).trans (D.small _ (D.index i hi))) (by positivity)
    (fun i hi => D.nonneg _ (D.index i hi)) cap
  linarith only [lower, D.error, cost, pay, hh]

theorem clipped_peak :
    ∃ c₀ > (0 : ℝ), ∀ {n k a h : ℕ} {P : Packing (Fin n) k k}
      {c : ℕ → Ordered.Arc} {col : Fin n → ℕ} {τ e : ℕ → ℝ} {E t p : ℝ},
      P.StrictlyCompressed → 0 < h → a + h ≤ k → P.waste ≤ E →
      Columns P c a h col τ e →
      holeArea P (rows a h) + 3 * (h + 4) * (∑ j ∈ Finset.Ico 0 k, (τ j ^ 2 + 2 * e j)) ≤
        h / 8 →
      0 ≤ t → t ≤ p → 0 < p → p * E ^ (5 / 3 : ℝ) ≤ c₀ →
      ∃ j < k, p ≤ |(c (j + 1)).coeff t| := by
  obtain ⟨C, pc, use⟩ := clipped_peak_on
  refine ⟨C, pc, ?_⟩
  intro n k a h P c col τ e E t p strict ph inside
  exact use (short_on (by omega) strict _) ph inside

end SquarePacking.Deficiency.StripCover
