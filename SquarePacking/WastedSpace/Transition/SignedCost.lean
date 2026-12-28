module

public import SquarePacking.WastedSpace.Transition.WrappedCost
public import SquarePacking.WastedSpace.SharpWaste.SignedLines
import Mathlib.Tactic.Linarith

/-! # Transferring the positive phase to the signed angle field -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

variable {r t s L ε : ℝ} {n : ℕ}

/-- Unlike the fixed-shift estimate, this uses no restriction ε ≤ r.
The fixed positive lower bound on the phase replaces that restriction. -/
theorem positive_cost (P : Packing (Fin n) L L) (d : TransportDirection)
    (hl : 0 ≤ L) (ht : 0 < t) (hu : t ≤ 1 / 2) (hs : s ≤ 0)
    (he : ε ≤ 1 / 4) (hr : r ≤ 1 / 4) {g : Point → ℝ} (hg : Measurable g) {x : ℝ}
    (high : 1 / 4 ≤ sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s L x)
    (low : lineEnergy d g x ≤ ENNReal.ofReal ((2 - t ^ 2) * (1 - r - ε))) :
    ENNReal.ofReal ε ≤ defect r (sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s L x) +
      lineMass d (speedError P t g) x := by
  let J := sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s L x
  let w p := ENNReal.ofReal (g p ^ 2 / (2 - t ^ 2))
  have den : 0 < 2 - t ^ 2 := one_pos.trans_le (one_le_denominator ht.le hu)
  have base : lineMass d w x ≤ ENNReal.ofReal (1 - r - ε) := by
    unfold lineMass w
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr den.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right low _).trans_eq
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr den.le), inv_mul_cancel_left₀ den.ne']
  have mw : Measurable (fun v => w (d.physical (x,v))) :=
    (((hg.comp (d.physical.continuous.measurable.comp (measurable_const.prodMk
      measurable_id))).pow_const 2).div_const _).ennreal_ofReal
  have cmp : ENNReal.ofReal J ≤ ENNReal.ofReal (1 - r - ε) +
      lineMass d (speedError P t g) x := by
    apply le_trans _ (add_le_add base le_rfl)
    unfold J lineMass
    rw [phase_integral P d hl ht.le hs, ← lintegral_add_left mw]
    apply (setLIntegral_le_lintegral _ _).trans
    exact lintegral_mono (fun _ => le_add_tsub)
  change 1 / 4 ≤ J at high
  by_cases good : ε ≤ 1 - r - J
  · apply le_add_right
    exact ENNReal.ofReal_le_ofReal (le_min (he.trans high) good)
  have lower := tsub_le_iff_right.mpr (cmp.trans_eq (add_comm ..))
  rw [← ENNReal.ofReal_sub _ (by linarith)] at lower
  apply le_trans _ (add_le_add le_rfl lower)
  change ENNReal.ofReal ε ≤ ENNReal.ofReal (min J (1 - r - J)) + _
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rcases le_total J (1 - r - J) with h | h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]; linarith

theorem signed_cost :
    ∃ A > (0 : ℝ), ∀ {n : ℕ} {L t δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < t → t ≤ 1 / 2 → 0 < δ → δ ≤ Real.pi / 8 → t ≤ δ ^ 2 →
    let G := signedField P.pinwheelCompletion δ
    (∫⁻ z, speedError P t (fun p => |G p|) z) ≤
      ENNReal.ofReal (A * (P.waste / t + t * P.waste ^ 2)) := by
  obtain ⟨C,hc,err⟩ := exists_speedError_bound
  obtain ⟨B,hb,miss⟩ := exists_signed_missedTilt_bound
  obtain ⟨D,hd,angles⟩ := exists_realPacking_angularEnergy_bound.{0}
  refine ⟨C + 2 * B + 8 * D,by positivity,?_⟩
  intro n L t δ P hl ht hu hp hδ htδ G
  have cg : Continuous G :=
    (contDiff_signedField _ (P.pinwheelCompletion_disjoint hl hl) hp).continuous
  have hn := P.waste_nonneg hl hl
  have en : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (err P hl ht hu cg.abs.measurable).trans
  apply (add_le_add le_rfl (mul_le_mul_right (miss P hl hp hδ htδ) _)).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have tw : t * P.waste ≤ P.waste / t := (le_div_iff₀ ht).mpr (by
    linarith only [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith) hn])
  linarith only [mul_le_mul_of_nonneg_left tw (show 0 ≤ C + 2 * B by positivity),
    mul_le_mul_of_nonneg_left (angles _ P hl hl) ht.le,
    show 0 ≤ (C + 2 * B) * (t * P.waste ^ 2) by positivity,
    show 0 ≤ D * (P.waste / t) by positivity]

end SquarePacking.WastedSpace.Transition
