module

public import SquarePacking.WastedSpace.Transition.SectionControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Resolving both phase choices near an integer -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

/-- A straight section stops at the outgoing wall. Extending the integral
beyond that wall would need a separate estimate on the exterior tail. -/
def sectionLoss (q : Point → ℝ) (s L x : ℝ) := -(∫ t in s..L, q (x,t))

/-- Small exactly near the incoming integer or above the first complete turn.
Keeping the first argument is essential as the shift tends to zero. -/
def defect (r m : ℝ) := ENNReal.ofReal (min m (1 - r - m))

theorem chord (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (v m : ℝ) :
    defect r m ≤ ‖gridPhase (k + r) - gridPhase v‖ₑ + ENNReal.ofReal |v + m| := by
  let t := k + r - v
  have eq : ‖gridPhase (k + r) - gridPhase v‖ = boundaryPhaseDefect t := by
    have h := gridPhase_add t v
    rw [show t + v = k + r by unfold t; ring] at h
    rw [h, ← sub_one_mul, norm_mul, norm_gridPhase, mul_one, boundaryPhaseDefect]
  rw [← ofReal_norm, eq, ← ENNReal.ofReal_add
    (show 0 ≤ boundaryPhaseDefect t from norm_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have dist : |t - (round t : ℝ)| ≤ boundaryPhaseDefect t :=
    (show integerDistance t ≤ 4 * integerDistance t by
      linarith [show 0 ≤ integerDistance t from abs_nonneg _]).trans
        (boundaryPhaseDefect_bounds t).1
  obtain ⟨lo, hi⟩ := abs_le.mp dist
  rcases le_or_gt (round t) (k : ℤ) with h | h
  · have step : (round t : ℝ) ≤ k := by exact_mod_cast h
    apply min_le_of_left_le
    linarith only [hi, hr, step, le_abs_self (v + m), show t = k + r - v from rfl]
  have step : (k : ℝ) + 1 ≤ (round t : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
  apply min_le_of_right_le
  linarith only [lo, step, neg_le_abs (v + m), show t = k + r - v from rfl]

/-- A single prediction controls the two phases and the variation over
every strip width. The cutoff and the fractional part can vary together. -/
theorem phase_bound :
    ∃ C B δ : ℝ, 0 < C ∧ 0 < B ∧ 0 < δ ∧ ∀ {k n : ℕ} {r τ : ℝ},
    0 ≤ r → 0 < τ → τ ≤ δ → ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
    let q := gridPhaseRate d P.pinwheelCompletion τ
    ∃ s : ℝ, s < 0 ∧
      (∫⁻ x in Icc 0 (k + r), defect r (sectionLoss q s (k + r) x)) ≤
        ENNReal.ofReal (C * (P.waste / τ + τ * P.waste ^ 2)) ∧
      ∀ w : ℝ, 0 ≤ w → (∫⁻ x, stripVariation q w x) ≤
        ENNReal.ofReal (B * w * τ * P.waste) := by
  obtain ⟨A,B,D,δ,hA,hB,hD,hδ,choose⟩ := section_control
  refine ⟨5 * A + D * B,B,min 1 δ,by positivity,hB,by positivity,?_⟩
  intro k n r τ hr ht hτ P d q
  let L := (k : ℝ) + r
  let E := P.waste
  let tile := P.pinwheelCompletion
  let pad := D * E
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := P.waste_nonneg hL hL
  have hq : ContDiff ℝ 1 q :=
    (contDiff_gridPhaseRate d tile (P.pinwheelCompletion_disjoint hL hL) ht.le).of_le (by simp)
  obtain ⟨s,F,hs,disp,pred,widths⟩ := choose hr ht (hτ.trans (min_le_right ..)) P d
  let e (x : ℝ) := ‖d.phase tile (x, L) - gridPhase (F.predictedLift q (x, L))‖ₑ
  have point (x : ℝ) (hx : x ∈ Icc 0 L) :
      defect r (sectionLoss q s L x) ≤ e x + stripVariation q pad x := by
    have hw : d.width L L = L := by cases d <;> rfl
    have hh : d.height L L = L := by cases d <;> rfl
    have edge := d.pinwheel_phase_on_boundary P hL hL (x := x) (t := L)
      (by rwa [hw]) (Or.inr hh.symm)
    dsimp only [e, tile]
    rw [edge]
    apply (chord k hr (F.predictedLift q (x,L)) _).trans
    exact add_le_add le_rfl (path_difference hq (F.continuous_trajectory _) (disp x) s L)
  have cost : (∫⁻ x in Icc 0 L, e x) ≤ ENNReal.ofReal (5 * A * (E / τ)) := by
    apply le_trans _ ((pred 2 (by norm_num)).trans ?_)
    · apply lintegral_mono
      intro x
      refine le_min ?_ le_rfl
      dsimp only [e]
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      apply (norm_sub_le ..).trans
      simp only [TransportDirection.phase,norm_gridPhase]; norm_num
    apply ENNReal.ofReal_le_ofReal
    have aux : E ≤ E / τ :=
      (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hE (hτ.trans (min_le_left ..)))
    unfold E at *
    linarith only [mul_le_mul_of_nonneg_left aux hA.le]
  refine ⟨s, hs, ?_, widths⟩
  have variation := widths pad (by unfold pad; positivity)
  apply (setLIntegral_mono' measurableSet_Icc point).trans
  rw [lintegral_add_right _ (measurable_stripVariation hq pad)]
  apply (add_le_add cost ((setLIntegral_le_lintegral _ _).trans variation)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold pad
  change _ ≤ (5 * A + D * B) * (E / τ + τ * E ^ 2)
  linarith only [show 0 ≤ 5 * A * (τ * E ^ 2) by positivity,
    show 0 ≤ D * B * (E / τ) by positivity]

end SquarePacking.WastedSpace.Transition
