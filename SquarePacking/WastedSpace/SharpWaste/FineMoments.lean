module

public import SquarePacking.WastedSpace.SharpWaste.FineTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two moment estimates from the sharp tail

Sum upwards for the part of the first moment above s² and downwards
for the energy capped at s². The last term in the second estimate
counts all tiles at the smallest scale.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {n : ℕ} {L : ℝ}

def excess (P : Packing (Fin n) L L) (s : ℝ) : ℝ :=
  ∑ i, max ((P.tile i).inclination - s ^ 2) 0

def cappedEnergy (P : Packing (Fin n) L L) (s : ℝ) : ℝ :=
  ∑ i, min (P.tile i).inclination (s ^ 2) ^ 2

private theorem excess_step (P : Packing (Fin n) L L) (s : ℝ) :
    excess P s ≤ excess P (2 * s) + P.tiltTail (s ^ 2) * (3 * s ^ 2) := by
  rw [excess, excess, Packing.tiltTail, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact max_le (by linarith [le_max_left ((P.tile i).inclination - (2 * s) ^ 2) 0])
      (add_nonneg (le_max_right ..) (by positivity))
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), add_zero]
    exact le_max_right ..

private theorem cap_step (P : Packing (Fin n) L L) (s : ℝ) :
    cappedEnergy P (2 * s) ≤ cappedEnergy P s + P.tiltTail (s ^ 2) * (2 * s) ^ 4 := by
  rw [cappedEnergy, cappedEnergy, Packing.tiltTail, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact (pow_le_pow_left₀ (le_min (P.tile i).inclination_nonneg (sq_nonneg _))
      (min_le_right _ ((2 * s) ^ 2)) 2).trans_eq (by ring)
  · rename_i h
    have low := le_of_not_ge h
    rw [min_eq_left low, min_eq_left (low.trans (by nlinarith)), add_zero]

/-- The first moment at a free splitting scale. -/
theorem inclination_sum_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {R s : ℝ}, P.waste ≤ R → 0 < s → 1 ≤ R * s →
        (∑ i, (P.tile i).inclination) ≤ n * s ^ 2 + C * R ^ 2 / s := by
  obtain ⟨C, hc, tail⟩ := fine_tiltTail_bound
  refine ⟨6 * C, by positivity, ?_⟩
  intro n L P hl R s hE hs hR
  have decomp : (∑ i, (P.tile i).inclination) ≤ n * s ^ 2 + excess P s := by
    have eq : (n : ℝ) * s ^ 2 = ∑ _i : Fin n, s ^ 2 := by simp
    rw [eq, excess, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [le_max_left ((P.tile i).inclination - s ^ 2) 0]
  apply decomp.trans
  apply add_le_add le_rfl
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / s) (by norm_num : (1 : ℝ) < 2)
  have reach := (div_lt_iff₀ hs).mp hm
  clear hm decomp
  induction m generalizing s with
  | zero =>
    have h : 1 ≤ s := by simpa using reach.le
    have eq : excess P s = 0 := Finset.sum_eq_zero fun i _ =>
      max_eq_right (sub_nonpos.mpr (by nlinarith [(P.tile i).inclination_le, Real.pi_le_four]))
    rw [eq]
    positivity
  | succ m ih =>
    have next := ih (s := 2 * s) (by positivity) (by linarith)
      (by rw [pow_succ, mul_assoc] at reach; exact reach)
    apply (excess_step P s).trans
    rw [le_div_iff₀ hs]
    rw [le_div_iff₀ (by positivity)] at next
    linarith only [next, tail P hl hE hs hR]

/-- The endpoint term remains valid for every cap, even below R⁻². -/
theorem capped_energy_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {R s : ℝ}, P.waste ≤ R → 0 < R → 0 < s →
        cappedEnergy P s ≤ 16 * n / R ^ 4 + C * R ^ 2 * s := by
  obtain ⟨C, hc, tail⟩ := fine_tiltTail_bound
  refine ⟨16 * C, by positivity, ?_⟩
  intro n L P hl R s hE hr hs
  have small (t : ℝ) (ht : 0 < t) (h : R * t ≤ 2) :
      cappedEnergy P t ≤ 16 * n / R ^ 4 + 16 * C * R ^ 2 * t := by
    apply le_add_of_le_of_nonneg _ (by positivity)
    have eq : 16 * n / R ^ 4 = ∑ _i : Fin n, (2 / R) ^ 4 := by simp; ring
    rw [eq, cappedEnergy]
    apply Finset.sum_le_sum
    intro i _
    have le : t ≤ 2 / R := (le_div_iff₀ hr).mpr (by linarith)
    exact (pow_le_pow_left₀ (le_min (P.tile i).inclination_nonneg (sq_nonneg _))
      ((min_le_right _ _).trans (pow_le_pow_left₀ ht.le le 2)) 2).trans_eq (by ring)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R * s) (by norm_num : (1 : ℝ) < 2)
  induction m generalizing s with
  | zero => exact small s hs (by norm_num at hm; linarith)
  | succ m ih =>
    by_cases low : R * s ≤ 2
    · exact small s hs low
    have bound := ih (s := s / 2) (by positivity) (by rw [pow_succ] at hm; linarith)
    have t := tail P hl hE (half_pos hs) (by linarith)
    have step := cap_step P (s / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at step
    linarith only [step, bound, mul_le_mul_of_nonneg_right t hs.le]

end SquarePacking.WastedSpace.SharpWaste
