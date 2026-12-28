module

public import SquarePacking.WastedSpace.SharpWaste.LineEnergy
public import SquarePacking.WastedSpace.SharpWaste.SignedError
public import SquarePacking.WastedSpace.Transition.SectionControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Low-energy lines when the distance to the next integer shrinks

The shortfall needed to exclude a line is only ε. Cap the prediction error
at ε before integrating. This preserves the factor ε on exceptional paths
while leaving the straightening and speed errors unchanged.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open SharpWaste

private theorem speed_bound :
    ∃ H > (0 : ℝ), ∀ {n : ℕ} {L τ δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < τ → τ ≤ 1 / 2 → 0 < δ → δ ≤ Real.pi / 8 → τ ≤ δ ^ 2 →
    let G := signedField P.pinwheelCompletion δ
    (∫⁻ z, speedError P τ (fun p => |G p|) z) ≤
      ENNReal.ofReal (H * (P.waste + τ * P.waste ^ 2)) := by
  obtain ⟨C,hc,err⟩ := exists_speedError_bound
  obtain ⟨B,hb,miss⟩ := exists_signed_missedTilt_bound
  obtain ⟨D,hd,angles⟩ := exists_realPacking_angularEnergy_bound.{0}
  refine ⟨C + 2 * B + 8 * D,by positivity,?_⟩
  intro n L τ δ P hl ht hu hp hδ htδ G
  have cg : Continuous G :=
    (contDiff_signedField _ (P.pinwheelCompletion_disjoint hl hl) hp).continuous
  have hn := P.waste_nonneg hl hl
  have en : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (err P hl ht hu cg.abs.measurable).trans
  apply (add_le_add le_rfl (mul_le_mul_right (miss P hl hp hδ htδ) _)).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * τ),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have small := mul_le_of_le_one_left hn (show τ ≤ 1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ C + 2 * B by positivity),
    mul_le_mul_of_nonneg_left (angles _ P hl hl) ht.le,
    show 0 ≤ (C + 2 * B) * τ * P.waste ^ 2 by positivity, show 0 ≤ D * P.waste by positivity]

/-- The width of lines below the signed energy threshold. After division
by ε, the term proportional to waste / τ is independent of ε. -/
theorem signed_line_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {k n : ℕ} {r τ δ ε : ℝ},
      0 < τ → τ ≤ η → 0 < δ → δ ≤ Real.pi / 8 → τ ≤ δ ^ 2 →
      0 < ε → ε ≤ r → ε ≤ 1 - r →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
      volume {x ∈ Icc 0 (k + r) | lineEnergy d (signedField P.pinwheelCompletion δ) x ≤
          ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))} ≤
        ENNReal.ofReal (C * (P.waste + ε * (P.waste / τ) + τ * P.waste ^ 2) / ε) := by
  obtain ⟨A,B,D,η,pa,pb,pd,pη,choose⟩ := Transition.section_control
  obtain ⟨H,ph,speed⟩ := speed_bound
  refine ⟨2 * A + B * D + H,min η (1/2),by positivity,by positivity,?_⟩
  intro k n r τ δ ε ht hu hp hδ htδ he hr hv P d
  let L := (k : ℝ) + r
  let E := P.waste
  let tile := P.pinwheelCompletion
  let G := signedField tile δ
  let q := gridPhaseRate d tile τ
  let g := fun p => |G p|
  let w := speedError P τ g
  let S := {x ∈ Icc 0 L | lineEnergy d G x ≤ ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))}
  have pr := he.le.trans hr
  have hl : 0 ≤ L := by unfold L; positivity
  have ne : 0 ≤ E := P.waste_nonneg hl hl
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs := hu.trans (min_le_right ..)
  have hq : ContDiff ℝ 1 q := (contDiff_gridPhaseRate d tile hd ht.le).of_le (by simp)
  have cg : Continuous G := (contDiff_signedField _ hd hp).continuous
  have ms : MeasurableSet S := measurableSet_Icc.inter (measurableSet_le
    (measurable_lineMass d (cg.measurable.pow_const 2).ennreal_ofReal) measurable_const)
  have mw := measurable_speedError P hl ht.le cg.abs.measurable
  obtain ⟨s,F,start,disp,pred,widths⟩ := choose pr ht (hu.trans (min_le_left ..)) P d
  let cost (x : ℝ) := ‖d.phase tile (x,L) - gridPhase (F.predictedLift q (x,L))‖ₑ
  have point (x : ℝ) (hx : x ∈ S) :
      ENNReal.ofReal ε ≤ min (ENNReal.ofReal ε) (cost x) +
        stripVariation q (D * E) x + lineMass d w x := by
    rcases le_total (ENNReal.ofReal ε) (cost x) with low | high
    · rw [min_eq_left low]
      exact le_add_right (le_add_right le_rfl)
    rw [min_eq_right high]
    have eq : lineEnergy d g = lineEnergy d G := by simp only [lineEnergy,g,sq_abs]
    apply (lineEnergy_shortfall P d hr hv ht hs (g := g) cg.abs.measurable
      (x := x) (by rw [eq]; exact hx.2)).trans
    apply add_le_add _ le_rfl
    have hw : d.width L L = L := by cases d <;> rfl
    have hh : d.height L L = L := by cases d <;> rfl
    have edge := d.pinwheel_phase_on_boundary P hl hl (x := x) (t := L)
      (by rw [hw]; exact hx.1) (Or.inr hh.symm)
    unfold cost tile
    rw [edge]
    exact exit_comparison tile hd d ht.le k (start.le.trans hl) F x (disp x)
  rw [ENNReal.ofReal_div_of_pos he]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr he).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, ← setLIntegral_const]
  apply (setLIntegral_mono' ms point).trans
  rw [lintegral_add_right _ (measurable_lineMass d mw),
    lintegral_add_right _ (measurable_stripVariation hq (D * E))]
  have sub : S ⊆ Icc 0 L := fun _ hx => hx.1
  have vel : (∫⁻ x in S, lineMass d w x) ≤ ENNReal.ofReal (H * (E + τ * E ^ 2)) := by
    apply (setLIntegral_le_lintegral S _).trans
    rw [lintegral_lineMass d mw]
    exact speed P hl ht hs hp hδ htδ
  apply (add_le_add (add_le_add ((lintegral_mono_set sub).trans (pred ε he.le))
    ((setLIntegral_le_lintegral S _).trans (widths (D * E) (by positivity)))) vel).trans
  change ENNReal.ofReal (A * (E + ε * (2 * (E / τ)))) + _ + _ ≤
    ENNReal.ofReal (_ * (E + ε * (E / τ) + τ * E ^ 2))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [show 0 ≤ A * (E + 2 * τ * E ^ 2) by positivity,
    show 0 ≤ B * D * (E + ε * (E / τ)) by positivity, show 0 ≤ H * ε * (E / τ) by positivity]

end SquarePacking.WastedSpace.BelowInteger
