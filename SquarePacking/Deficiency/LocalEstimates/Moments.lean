module

public import SquarePacking.WastedSpace.SharpWaste.FieldMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two ends of the angle distribution

The small-angle moment retains the endpoint term from the full tile count.
For large inclinations sum the fine tail from the chosen threshold upward,
so no term proportional to the number of small tiles remains.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace

variable {n : ℕ} {L : ℝ}

/-- First moment of the tiles of inclination at least s². -/
def upperMoment (P : Packing (Fin n) L L) (s : ℝ) : ℝ :=
  ∑ i, if s ^ 2 ≤ (P.tile i).inclination then (P.tile i).inclination else 0

private theorem one_band (P : Packing (Fin n) L L) (s : ℝ) :
    upperMoment P s ≤ upperMoment P (2 * s) + P.tiltTail (s ^ 2) * (4 * s ^ 2) := by
  rw [upperMoment, upperMoment, Packing.tiltTail, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> nlinarith [(P.tile i).inclination_nonneg]

/-- In particular take s² = ν/2 for the upper range in the wall estimates. -/
theorem upper_moment :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {E s : ℝ}, P.waste ≤ E → 0 < s → 1 ≤ E * s →
        upperMoment P s ≤ C * E ^ 2 / s := by
  obtain ⟨C, pc, tail⟩ := fine_tiltTail_bound
  refine ⟨8 * C, by positivity, ?_⟩
  intro n L P hl E s he ps big
  obtain ⟨m, high⟩ := pow_unbounded_of_one_lt (2 / s) (by norm_num : (1 : ℝ) < 2)
  have reach := (div_lt_iff₀ ps).mp high
  clear high
  induction m generalizing s with
  | zero =>
    have h : 2 < s := by simpa using reach
    have eq : upperMoment P s = 0 := Finset.sum_eq_zero fun i _ =>
      ite_eq_right (by nlinarith [(P.tile i).inclination_le, Real.pi_le_four])
    rw [eq]
    positivity
  | succ m ih =>
    have next := ih (s := 2 * s) (by positivity) (by linarith)
      (by rw [pow_succ, mul_assoc] at reach; exact reach)
    apply (one_band P s).trans
    rw [le_div_iff₀ ps]
    rw [le_div_iff₀ (by positivity)] at next
    linarith only [next, tail P hl he ps big]

/-- On a waste budget E ≥ 1 and s ≤ 1 the smoothing error is absorbed in
the main term. Taking s² = ηd or K e gives the two truncations. -/
theorem lower_moments :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {E δ s : ℝ}, P.waste ≤ E → 1 ≤ E → 0 < δ → δ ≤ Real.pi / 8 → 0 < s → s ≤ 1 →
      let g := fun p => ‖capField P.pinwheelCompletion δ p‖
      let B := 16 * n / E ^ 4 + C * E ^ 2 * s
      cappedEnergy P s ≤ B ∧
        (∫⁻ p, ENNReal.ofReal (min (g p) (s ^ 2) ^ 2)) ≤ ENNReal.ofReal B := by
  obtain ⟨A, pa, raw⟩ := capped_energy_bound
  obtain ⟨_, B, C, _, pb, pc, smooth⟩ := smoothed_moment_bound
  refine ⟨A + B + 2 * C, by positivity, ?_⟩
  intro n L P hl E δ s he large hp hs ps ss g bound
  have pe := zero_lt_one.trans_le large
  obtain ⟨it, cost⟩ := (smooth P hl he pe hp hs).2.2 ps
  constructor
  · apply (raw P hl he pe ps).trans
    unfold bound
    have : A ≤ A + B + 2 * C := by linarith
    gcongr
  rw [← ofReal_integral_eq_lintegral_ofReal it (ae_of_all _ fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply cost.trans
  have cmp : s ^ 2 * P.waste ≤ s * E ^ 2 :=
    mul_le_mul (by nlinarith) (he.trans (by nlinarith)) (P.waste_nonneg hl hl) ps.le
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left cmp pc.le, show 0 ≤ A * E ^ 2 * s by positivity]

end SquarePacking.Deficiency.LocalEstimates
