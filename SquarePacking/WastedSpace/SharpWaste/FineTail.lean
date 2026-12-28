module

public import SquarePacking.WastedSpace.SharpWaste.BandBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilt counts down to inclination R⁻²

On each doubling of s, the fourfold tilt band contributes O(R²s)
to the angular energy. The tail above the next band is discounted by
a factor of eight. No bound on the number of orientations is used.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem high_energy {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    {x : ℝ} (hx : 0 ≤ x) :
    P.tiltTail x * x ^ 2 ≤ (∑ i, bandEnergy P x i) + P.tiltTail (4 * x) * x ^ 2 := by
  rw [Packing.tiltTail, Packing.tiltTail, ← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_const, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold bandEnergy
  simp only [mem_Icc, ite_and]
  split_ifs <;> nlinarith [(P.tile i).inclination_nonneg]

end SquarePacking.WastedSpace.SharpWaste

namespace SquarePacking.WastedSpace
open SharpWaste

/-- For a square packing of waste at most R and inclination x = s² ≥ R⁻²,
the number of tiles of inclination at least x is O(R² x^(-3/2)). -/
theorem fine_tiltTail_bound :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {R s : ℝ}, P.waste ≤ R → 0 < s → 1 ≤ R * s →
        P.tiltTail (s ^ 2) * s ^ 3 ≤ C * R ^ 2 := by
  obtain ⟨B, δ, hB, hδ, band⟩ := fourfold_band_estimate
  obtain ⟨A, hA, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  let C := max (A / δ) (2 * B)
  have hc : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hc, ?_⟩
  intro L n P hL R s hE hs hsize
  have hw := P.waste_nonneg hL hL
  have hr := hw.trans hE
  have basic (t : ℝ) (ht : 0 < t) (large : δ ≤ t ∨ P.waste = 0) :
      P.tiltTail (t ^ 2) * t ^ 3 ≤ C * R ^ 2 := by
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      _ = P.tiltTail (t ^ 2) * (t ^ 2) ^ 2 := by ring
      _ ≤ P.angularEnergy := P.tiltTail_le_energy (sq_nonneg _)
      _ ≤ A * P.waste ^ 2 := coarse (Fin n) P hL hL
      _ ≤ _ := by
        rcases large with le | zero
        · have cmp := ((div_le_iff₀ hδ).mp (show A / δ ≤ C from le_max_left ..)).trans
            (mul_le_mul_of_nonneg_left le hc.le)
          exact (mul_le_mul cmp (pow_le_pow_left₀ hw hE 2) (sq_nonneg _) (by positivity)).trans_eq
            (by ring)
        · rw [zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
          positivity
  rcases hw.eq_or_lt with eq | pos
  · exact basic s hs (Or.inr eq.symm)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (δ / s) (by norm_num : (1 : ℝ) < 2)
  have reach := (div_lt_iff₀ hs).mp hm
  clear hm
  induction m generalizing s with
  | zero => exact basic s hs (Or.inl (by simpa using reach.le))
  | succ m ih =>
    by_cases high : δ ≤ s
    · exact basic s hs (Or.inl high)
    have next := ih (s := 2 * s) (by positivity)
      (by linarith [mul_nonneg hr hs.le]) (by rw [pow_succ, mul_assoc] at reach; exact reach)
    have energy := band P hL pos hs (le_of_not_ge high) hE hsize
    have step := high_energy P (sq_nonneg s)
    rw [show 4 * s ^ 2 = (2 * s) ^ 2 by ring] at step
    have b := mul_le_mul_of_nonneg_right (show 2 * B ≤ C from le_max_right ..)
      (by positivity : 0 ≤ R ^ 2 * s)
    apply (mul_le_mul_iff_left₀ hs).mp
    linarith only [step, energy, b, mul_le_mul_of_nonneg_right next hs.le,
      show 0 ≤ C * R ^ 2 * s by positivity]

end SquarePacking.WastedSpace
