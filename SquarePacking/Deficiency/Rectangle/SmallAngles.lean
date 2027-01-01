module

public import SquarePacking.Deficiency.Rectangle.Projection
public import SquarePacking.WastedSpace.SharpWaste.FineMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small inclinations on a wide board

At angle s² use the fine tail with budget max(E, 1/s). After multiplying
by s⁴ this costs O(E²s + 1/s). Stop the doubling sum at s = 1/√k, where
the projected first moment pays O(E) for all smaller angles together.
-/

public section

open SquarePacking.WastedSpace SquarePacking.WastedSpace.SharpWaste

namespace SquarePacking.Deficiency.Rectangle

variable {n k m r : ℕ} {P : Packing (Fin m) n k} {Q : Packing (Fin r) n n}

/-- The estimate holds all the way down to zero, with a reciprocal error. -/
theorem tail_energy :
    ∃ C > (0 : ℝ), ∀ {m : ℕ} {L : ℝ} (Q : Packing (Fin m) L L), 0 ≤ L →
      ∀ {E s : ℝ}, Q.waste ≤ E → 0 < s →
        Q.tiltTail (s ^ 2) * s ^ 4 ≤ C * (E ^ 2 * s + 1 / s) := by
  obtain ⟨C, pc, tail⟩ := fine_tiltTail_bound
  refine ⟨C, pc, ?_⟩
  intro m L Q hl E s he hs
  rw [show s ^ 4 = s ^ 3 * s by ring, ← mul_assoc]
  rcases le_total (1 / s) E with large | small
  · apply (mul_le_mul_of_nonneg_right (tail Q hl he hs ((div_le_iff₀ hs).mp large)) hs.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) pc.le
  have h := tail Q hl (he.trans small) hs (div_mul_cancel₀ 1 hs.ne').symm.le
  apply (mul_le_mul_of_nonneg_right h hs.le).trans
  rw [mul_assoc, sq (1 / s), mul_assoc (1 / s), div_mul_cancel₀ _ hs.ne', mul_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) pc.le

private theorem double_cap (Q : Packing (Fin r) n n) (s : ℝ) :
    cappedEnergy Q (2 * s) ≤ cappedEnergy Q s + Q.tiltTail (s ^ 2) * (2 * s) ^ 4 := by
  rw [cappedEnergy, cappedEnergy, Packing.tiltTail, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact (pow_le_pow_left₀ (le_min (Q.tile i).inclination_nonneg (sq_nonneg _))
      (min_le_right _ ((2 * s) ^ 2)) 2).trans_eq (by ring)
  · rename_i h
    have low := le_of_not_ge h
    rw [min_eq_left low, min_eq_left (low.trans (by nlinarith)), add_zero]

private theorem bottom (ext : SquareExtension P Q) {s A E : ℝ} (pa : 0 < A) (pe : 0 < E)
    (ps : 0 < s) (low : Real.sqrt k * s ≤ 2)
    (proj : ∑ i, (P.tile i).inclination ≤ A * E * k) :
    cappedEnergy Q s ≤ 4 * A * E := by
  have scale := pow_le_pow_left₀ (by positivity) low 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at scale
  calc
    _ ≤ (∑ j, (Q.tile j).inclination) * s ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq (min _ _)]
      exact mul_le_mul (min_le_left ..) (min_le_right ..)
        (le_min (Q.tile i).inclination_nonneg (sq_nonneg s)) (Q.tile i).inclination_nonneg
    _ ≤ A * E * k * s ^ 2 := by
      rw [ext.sum UnitSquare.inclination (fun _ h => h)]
      exact mul_le_mul_of_nonneg_right proj (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left scale (show 0 ≤ A * E by positivity)]

/-- No tile-count term. The terminal error is independent of both width
and cap. The estimate is stated on the extension for use with square lemmas. -/
theorem capped_energy :
    ∃ C > (0 : ℝ), ∀ {n k m r : ℕ} {P : Packing (Fin m) n k} {Q : Packing (Fin r) n n},
      SquareExtension P Q → ∀ {E s : ℝ}, P.waste ≤ E → 0 < E → 0 < s →
        cappedEnergy Q s ≤ C * (E ^ 2 * s + E + Real.sqrt k) := by
  obtain ⟨A, pa, proj⟩ := first_moment
  obtain ⟨C, pc, tail⟩ := tail_energy
  refine ⟨4 * A + 32 * C, by positivity, ?_⟩
  intro n k m r P Q ext E s he pe ps
  have cost := (proj P (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he pa.le) (Nat.cast_nonneg _))
  let R := Real.sqrt k
  have nr : 0 ≤ R := Real.sqrt_nonneg _
  suffices cappedEnergy Q s ≤ 4 * A * E + 16 * C * (E ^ 2 * s + 2 * R) by
    rw [show Real.sqrt k = R by rfl]
    linarith only [this, show 0 ≤ A * (E ^ 2 * s + R) by positivity,
      show 0 ≤ C * (E ^ 2 * s + 2 * E) by positivity]
  by_cases low : R * s ≤ 2
  · exact (bottom ext pa pe ps low cost).trans (le_add_of_nonneg_right (by positivity))
  have start : 1 ≤ R * s := by linarith
  clear low
  -- Carry the unused part of the reciprocal sum through the induction.
  suffices cappedEnergy Q s + 32 * C * (1 / s) ≤ 4 * A * E + 16 * C * (E ^ 2 * s + 2 * R) from
    (le_add_of_nonneg_right (by positivity)).trans this
  obtain ⟨j, reach⟩ := pow_unbounded_of_one_lt (R * s) (by norm_num : (1 : ℝ) < 2)
  induction j generalizing s with
  | zero => rw [pow_zero] at reach; exact (not_lt.mpr start reach).elim
  | succ j ih =>
    by_cases low : R * s ≤ 2
    · have cmp := mul_le_mul_of_nonneg_left ((div_le_iff₀ ps).mpr start)
        (show 0 ≤ 32 * C by positivity)
      linarith only [bottom ext pa pe ps low cost, cmp, show 0 ≤ C * E ^ 2 * s by positivity]
    rw [pow_succ] at reach
    have half := ih (s := s / 2) (by positivity) (by linarith) (by linarith)
    have step := double_cap Q (s / 2)
    rw [show 2 * (s / 2) = s by ring] at step
    have band := tail Q (Nat.cast_nonneg _) (ext.waste.le.trans he)
      (by positivity : 0 < s / 2)
    rw [show 1 / (s / 2) = 2 * (1 / s) by ring] at half band
    linarith only [step, half, band]

end SquarePacking.Deficiency.Rectangle
