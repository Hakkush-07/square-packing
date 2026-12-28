module

public import SquarePacking.WastedSpace.SharpWaste.LossBound
public import SquarePacking.WastedSpace.SharpWaste.SpeedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exceptional width for straight rows and columns

Bound the width of the lines where the integrated square of the field
is below the required threshold. The estimate includes the cost of
changing fields, which vanishes for the capped tile inclination.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Integral of the square of a field on a full straight section. -/
def lineEnergy (d : TransportDirection) (g : Point → ℝ) : ℝ → ℝ≥0∞ :=
  lineMass d (fun p => ENNReal.ofReal (g p ^ 2))

private theorem low_energy {r ε τ : ℝ} (hr : ε ≤ r) (hu : ε ≤ 1 - r)
    (ht : 0 < τ) (hs : τ ≤ 1 / 2) {d : TransportDirection} {g : Point → ℝ} {x : ℝ}
    (h : lineEnergy d g x ≤ ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))) :
    ENNReal.ofReal ε ≤ shortfall r
      (lineMass d (fun p => ENNReal.ofReal (g p ^ 2 / (2 - τ ^ 2))) x) := by
  have hd : 0 < 2 - τ ^ 2 := one_pos.trans_le (one_le_denominator ht.le hs)
  have hm : lineMass d (fun p => ENNReal.ofReal (g p ^ 2 / (2 - τ ^ 2))) x ≤
      ENNReal.ofReal (1 - r - ε) := by
    unfold lineMass
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right h _).trans_eq
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), inv_mul_cancel_left₀ hd.ne']
  apply le_min (ENNReal.ofReal_le_ofReal hr)
  apply le_trans _ (tsub_le_tsub_left hm _)
  rw [← ENNReal.ofReal_sub _ (sub_nonneg.mpr hu), sub_sub_cancel]

/-- A line with low energy must pay for the shortfall in phase or the speed error. -/
theorem lineEnergy_shortfall {n k : ℕ} {r ε τ : ℝ}
    (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection)
    (hr : ε ≤ r) (hu : ε ≤ 1 - r) (ht : 0 < τ) (hs : τ ≤ 1 / 2)
    {g : Point → ℝ} (hg : Measurable g) {x : ℝ}
    (h : lineEnergy d g x ≤ ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))) :
    ENNReal.ofReal ε ≤ shortfall r (lineLoss P.pinwheelCompletion d τ x) +
      lineMass d (speedError P τ g) x := by
  apply (low_energy hr hu ht hs h).trans
  apply shortfall_transfer
  have m : Measurable (fun t : ℝ => ENNReal.ofReal (g (d.physical (x, t)) ^ 2 / (2 - τ ^ 2))) :=
    (((hg.comp (d.physical.continuous.measurable.comp (measurable_const.prodMk
      measurable_id))).pow_const 2).div_const _).ennreal_ofReal
  unfold lineLoss lineMass
  rw [← lintegral_add_left m]
  apply lintegral_mono
  intro t
  dsimp only [speedError]
  exact le_add_tsub

/-- For every packing, the only additional cost for a comparison field `g`
is twice the cutoff times its missed tilt. -/
theorem exists_lineEnergy_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {k n : ℕ} {r τ ε : ℝ}, 0 < τ → τ ≤ δ →
      0 < ε → ε ≤ r → ε ≤ 1 - r →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection)
        {g : Point → ℝ}, Measurable g →
      volume {x ∈ Icc 0 (k + r) | lineEnergy d g x ≤
          ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))} * ENNReal.ofReal ε ≤
        ENNReal.ofReal (C * (P.waste / τ + τ * P.waste ^ 2)) +
          ENNReal.ofReal (2 * τ) * missedTilt P τ g := by
  obtain ⟨A, δ, hA, hδ, loss⟩ := exists_lineLoss_bound
  obtain ⟨B, hB, err⟩ := exists_speedError_bound
  refine ⟨A + B, min δ (1 / 2), by positivity, lt_min hδ (by norm_num), ?_⟩
  intro k n r τ ε ht hδ' he hr hu P d g hg
  let L := k + r
  let D := {x ∈ Icc 0 L | lineEnergy d g x ≤ ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))}
  let T := P.waste / τ + τ * P.waste ^ 2
  have hr₀ := he.le.trans hr
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := hδ'.trans (min_le_right ..)
  have mD : MeasurableSet D := measurableSet_Icc.inter (measurableSet_le
    (measurable_lineMass d (hg.pow_const 2).ennreal_ofReal) measurable_const)
  have m := measurable_speedError P hL ht.le hg
  have hE := P.waste_nonneg hL hL
  have hT : 0 ≤ T := by unfold T; positivity
  have width : volume D * ENNReal.ofReal ε ≤
      ENNReal.ofReal (A * T) + ∫⁻ p, speedError P τ g p := by
    rw [mul_comm, ← setLIntegral_const]
    apply (setLIntegral_mono' mD (fun x hx => lineEnergy_shortfall P d hr hu ht hs hg hx.2)).trans
    rw [lintegral_add_right _ (measurable_lineMass d m)]
    exact add_le_add ((lintegral_mono_set (show D ⊆ Icc 0 L from fun _ h => h.1)).trans
      (loss hr₀ ht (hδ'.trans (min_le_left ..)) P d))
      ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_lineMass d m))
  apply (width.trans (add_le_add le_rfl (err P hL ht hs hg))).trans
  rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have he' : P.waste ≤ P.waste / τ := (le_div_iff₀ ht).mpr
    (mul_le_of_le_one_right hE (by linarith))
  have aux : τ * P.waste ≤ T := (mul_le_of_le_one_left hE (by linarith)).trans
    (he'.trans (le_add_of_nonneg_right (by positivity)))
  rw [add_mul, mul_assoc B]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left aux hB.le)

/-- Unconditional line estimate with the actual tile angles, capped at `τ`. -/
theorem exists_capped_lineEnergy_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {k n : ℕ} {r τ ε : ℝ}, 0 < τ → τ ≤ δ →
      0 < ε → ε ≤ r → ε ≤ 1 - r →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
      volume {x ∈ Icc 0 (k + r) | lineEnergy d (cappedTilt P τ) x ≤
          ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))} ≤
        ENNReal.ofReal (C * (P.waste / τ + τ * P.waste ^ 2) / ε) := by
  obtain ⟨C, δ, hC, hδ, bound⟩ := exists_lineEnergy_bound
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro k n r τ ε ht hs he hr hu P d
  rw [ENNReal.ofReal_div_of_pos he]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr he).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  simpa only [missedTilt_self, mul_zero, add_zero] using
    bound ht hs he hr hu P d (measurable_cappedTilt P τ)

end SquarePacking.WastedSpace.SharpWaste
