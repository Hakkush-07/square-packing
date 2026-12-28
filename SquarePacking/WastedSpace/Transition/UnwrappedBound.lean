module

public import SquarePacking.WastedSpace.Transition.ExitCost
public import SquarePacking.WastedSpace.Transition.SectionControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated price for unwrapped rows and columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

/-- For waste of order k^(3/5), the error after division by r k is
small once r k^(2/5) is large. The cap r is essential in the last term. -/
theorem unwrapped_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {k n : ℕ} {r τ : ℝ},
    0 ≤ r → r ≤ 1 / 8 → 0 < τ → τ ≤ δ →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
      r * volume.real (lowLines P d) ≤
        C * (P.waste + r * (P.waste / τ + τ * P.waste ^ 2)) := by
  obtain ⟨A,B,D,δ,pa,pb,pd,pδ,choose⟩ := section_control
  obtain ⟨H,ph,error⟩ := exists_speedError_bound
  refine ⟨2 * A + 8 * H + 8 * B * D,min δ (1/2),by positivity,by positivity,?_⟩
  intro k n r τ hr hu ht hτ P d
  let L := (k : ℝ) + r
  let E := P.waste
  let tile := P.pinwheelCompletion
  let q := gridPhaseRate d tile τ
  let S := lowLines P d
  let w := speedError P τ (actualTilt P)
  have hl : 0 ≤ L := by unfold L; positivity
  have ne : 0 ≤ E := P.waste_nonneg hl hl
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs := hτ.trans (min_le_right ..)
  have hq : ContDiff ℝ 1 q := (contDiff_gridPhaseRate d tile hd ht.le).of_le (by simp)
  obtain ⟨s,F,start,disp,pred,widths⟩ := choose hr ht (hτ.trans (min_le_left ..)) P d
  have ms := measurable_lowLines P d
  have sub : S ⊆ Icc 0 L := fun _ h => h.1
  have mw := measurable_speedError P hl ht.le (measurable_actualTilt P)
  have fee := error P hl ht hs (measurable_actualTilt P)
  rw [missed_zero, mul_zero, add_zero] at fee
  have speed : (∫⁻ x in S, lineMass d w x) ≤ ENNReal.ofReal (H * τ * E) := by
    apply (setLIntegral_le_lintegral S _).trans
    rw [lintegral_lineMass d mw]
    exact fee
  have variation := widths (D * E) (by positivity)
  have mv := measurable_stripVariation hq (D * E)
  have sum : (∫⁻ _ in S, ENNReal.ofReal r) ≤
      ENNReal.ofReal (A * (E + r * (2 * (E / τ)))) +
      ENNReal.ofReal (8 * r) * (ENNReal.ofReal (H * τ * E) +
        ENNReal.ofReal (B * (D * E) * τ * E)) := by
    apply (setLIntegral_mono' ms (fun x hx =>
      exit_cost hr hu ht hs d F (start.le.trans hl) x hx (disp x))).trans
    have meas : Measurable (fun x => ENNReal.ofReal (8 * r) *
        (lineMass d w x + stripVariation q (D * E) x)) :=
      measurable_const.mul ((measurable_lineMass d mw).add mv)
    rw [lintegral_add_right _ meas,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ mv]
    exact add_le_add ((lintegral_mono_set sub).trans (pred r hr))
      (mul_le_mul_right (add_le_add speed ((setLIntegral_le_lintegral S _).trans variation)) _)
  rw [setLIntegral_const,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    at sum
  have cost := ENNReal.toReal_mono ENNReal.ofReal_ne_top sum
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def] at cost
  apply cost.trans
  have t : τ * E ≤ E / τ := (le_div_iff₀ ht).mpr (by
    linarith only [mul_le_mul_of_nonneg_left
      (show τ ^ 2 ≤ 1 by nlinarith) ne])
  change _ ≤ _ * (E + r * (E / τ + τ * E ^ 2))
  have a : 0 ≤ A * E := by positivity
  have b : 0 ≤ H * E := by positivity
  have c : 0 ≤ B * D * E := by positivity
  have f : 0 ≤ B * D * r * (E / τ) := by positivity
  have g : 0 ≤ (2 * A + 8 * H) * r * (τ * E ^ 2) := by positivity
  linarith only [a,b,c,f,g,
    mul_le_mul_of_nonneg_left t (show 0 ≤ H * r by positivity)]

end SquarePacking.WastedSpace.Transition
