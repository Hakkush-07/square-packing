module

public import SquarePacking.WastedSpace.SharpWaste.VectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local smoothing errors for the signed component

Near the signed axis the local orientation estimate controls the error.
Above half the cap the squared angle itself pays for the missed tilt,
provided the transport cutoff is at most the square of the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- The small-angle error is uniform in the cap and holds up to each tile boundary. -/
theorem exists_signedField_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ i p, p ∈ (tile i).closedTile →
      (tile i).inclination ≤ δ / 2 →
      |signedField tile δ p - (tile i).signedAngle| ≤
        C * (localWaste (⋃ k, (tile k).closedTile)ᶜ 10 p).toReal := by
  obtain ⟨C, hc, est⟩ := exists_capField_error
  refine ⟨C, hc, ?_⟩
  intro ι tile hd δ hp hs i p hi hsmall
  rw [← signedCap_eq hs (show (tile i).inclination ≤ δ by linarith)]
  exact (Complex.abs_re_le_norm (capField tile δ p - capVector δ (tile i))).trans
    (est tile hd hp hs i p hi)

/-- Smoothing the signed component misses at most a constant times waste plus
four times the angular energy. This avoids any exclusion of high-tilt columns. -/
theorem exists_signed_missedTilt_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L τ δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → τ ≤ δ ^ 2 →
      missedTilt P τ (fun p => |signedField P.pinwheelCompletion δ p|) ≤
        ENNReal.ofReal (C * P.waste + 4 * P.angularEnergy) := by
  obtain ⟨A, hA, bound⟩ := exists_signedField_error
  let b := (diskArea 10).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨A * b + 1, by positivity, ?_⟩
  intro n L τ δ P hL hp hs ht
  let tile := P.pinwheelCompletion
  let U := (⋃ i, (tile i).closedTile)ᶜ
  let w (i : Fin n) := (P.tile i).inclination ^ 2
  let G := signedField tile δ
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hE := P.waste_nonneg hL hL
  have nonneg (p) : 0 ≤ P.weightDensity w p :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) p
  have point (p : Point) : ENNReal.ofReal (cappedTilt P τ p - |G p|) ≤
      ENNReal.ofReal A * localWaste U 10 p + ENNReal.ofReal (4 * P.weightDensity w p) := by
    unfold cappedTilt
    by_cases mem : ∃ i, p ∈ (P.tile i).openTile
    · obtain ⟨i, hi⟩ := mem
      rw [P.weightDensity_of_mem _ hi, P.weightDensity_of_mem w hi]
      rcases le_total (P.tile i).inclination (δ / 2) with h | h
      · have loc : |G p - (P.tile i).signedAngle| ≤ A * (localWaste U 10 p).toReal :=
          bound tile hd hp hs (.inl i) p ((P.tile i).openTile_subset_closedTile hi) h
        have abs := abs_sub_abs_le_abs_sub (P.tile i).signedAngle (G p)
        rw [(P.tile i).abs_signedAngle, abs_sub_comm (P.tile i).signedAngle] at abs
        apply le_add_right
        have r := (sub_le_sub_right (min_le_left (P.tile i).inclination τ) |G p|).trans
          (abs.trans loc)
        simpa only [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_toReal (localWaste_ne_top U 10 p)]
          using ENNReal.ofReal_le_ofReal r
      · apply le_add_left
        apply ENNReal.ofReal_le_ofReal
        unfold w
        nlinarith [abs_nonneg (G p), min_le_right (P.tile i).inclination τ]
    · rw [P.weightDensity_of_outside _ (not_exists.mp mem),
        ENNReal.ofReal_of_nonpos (by linarith [abs_nonneg (G p)])]
      exact bot_le
  have energy : (∫⁻ p, ENNReal.ofReal (4 * P.weightDensity w p)) =
      ENNReal.ofReal (4 * P.angularEnergy) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((P.integrable_weightDensity w).const_mul 4)
      (ae_of_all _ fun p => mul_nonneg (by norm_num) (nonneg p)), integral_const_mul,
      P.integral_weightDensity]
    rfl
  have en : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m : Measurable (fun p => ENNReal.ofReal A * localWaste U 10 p) :=
    measurable_const.mul (measurable_localWaste U 10)
  apply (lintegral_mono point).trans
  rw [lintegral_add_left m,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_localWaste, energy,
    show volume U = ENNReal.ofReal P.waste from P.volume_pinwheelCompletion_uncovered hL,
    ← ENNReal.ofReal_toReal (diskArea_ne_top 10),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [b]
  linarith

end SquarePacking.WastedSpace.SharpWaste
