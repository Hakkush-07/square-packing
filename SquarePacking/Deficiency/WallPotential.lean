module

public import SquarePacking.Deficiency.WallPotential.Pointwise
public import SquarePacking.Deficiency.LocalEstimates.Moments
public import SquarePacking.Deficiency.PhysicalWindows.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global cost of the masked endpoint potential

The translated average costs O(U times waste) in excess of the
pointwise magnitude. The truncated second moment controls the
remaining mass after division by the positive floor. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPotential

open WastedSpace.SharpWaste

open PhysicalWindows Spans Charging

private theorem line_budget {v : Point → ℝ≥0∞} (mv : Measurable v) {U : ℝ} (pu : 0 < U) :
    (∫⁻ z : Point, lineError v U z.1 z.2) = ENNReal.ofReal (2 * U) * ∫⁻ z, v z := by
  have m : Measurable (fun z : Point => lineError v U z.1 z.2) := line_measurable mv U
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ m.aemeasurable]
  simp only [line_integral mv pu.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_prod_symm _ mv.aemeasurable]

/-- Use s² = cap + ξ e for the physical weights. No condition on the
eligibility of a short step is needed anywhere in these integrals. -/
theorem global_bounds :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {n : ℕ} {L δ E : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → P.waste ≤ E → 1 ≤ E → 0 < δ → δ ≤ Real.pi / 8 →
      ∀ {w : ℝ → ℝ} {γ ε U ξ e M cap s : ℝ}, Weight w γ ε →
        0 < U → 22 ≤ γ * U → 0 < ξ → 0 < e → 0 < M →
        0 ≤ cap → cap + ξ * e ≤ s ^ 2 → 0 < s → s ≤ 1 →
        ∀ d : TransportDirection,
        let g := magnitude P.pinwheelCompletion δ d
        let f := endpoint P.pinwheelCompletion δ (fun x => w (x / U)) U (U - 12)
          (∫ x, w x) ξ (e * U) M cap d
        let err := ENNReal.ofReal (C * U * P.waste)
        Measurable f ∧ (∀ z, f z ∈ Icc 0 cap) ∧
          (∫⁻ z, ENNReal.ofReal (max (f z - g z) 0)) ≤ err ∧
          (∫⁻ z, ENNReal.ofReal (f z)) ≤ err +
            ENNReal.ofReal ((ξ * e)⁻¹) * ENNReal.ofReal (16 * n / E ^ 4 + B * E ^ 2 * s) := by
  obtain ⟨C,pc,lines⟩ := packing_lines
  obtain ⟨B,pb,moment⟩ := LocalEstimates.lower_moments
  refine ⟨2 * C,B,by positivity,pb,?_⟩
  intro n L δ E P hl waste large hp hs w γ ε U ξ e M cap s weight pu wide px pe pM
    nc scale ps ss d g f err
  have pm : 0 < ∫ x, w x := by linarith [weight.mass,weight.narrow]
  obtain ⟨_,_,kernel⟩ := ShortSlope.rescale weight.smooth weight.range weight.support pm
  have wt := kernel (D := U - 12) pu (by linarith) (by linarith)
  obtain ⟨v,mv,total,control,_⟩ := lines P hl hp hs d
  have hd := P.pinwheelCompletion_disjoint hl hl
  have test := pointwise hd hp pu pm pe px pM nc scale wt.toPadded.toSectionWeight
    (by linarith) control
  have bound : (∫⁻ z : Point, lineError v U z.1 z.2) ≤ err := by
    rw [line_budget mv pu]
    apply (mul_le_mul_right total _).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have cw : ContDiff ℝ 1 (fun x => w (x / U)) :=
    (weight.smooth.of_le (by norm_num)).comp (contDiff_id.div_const _)
  refine ⟨endpoint_measurable hd hp hs cw _ _ _ _ _ _ _ _,fun z => ?_,
    (lintegral_mono fun z => (test z).1).trans bound,?_⟩
  · have k : f z ∈ Icc 0 (min cap (cut (ξ * e) |weightedMean (fun x => w (x / U))
        (U - 12) (U * ∫ x, w x) fun x => sectionAngle P.pinwheelCompletion δ d
          (z.1 + x,z.2)|)) := WallEndpoints.endpoint_bound pu pm pe px.le pM nc
    exact ⟨k.1,k.2.trans (min_le_left ..)⟩
  have ml : Measurable (fun z : Point => lineError v U z.1 z.2) := line_measurable mv U
  apply (lintegral_mono fun z => (test z).2).trans
  rw [lintegral_add_left ml,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply add_le_add bound
  apply mul_le_mul_right
  have mm : Measurable (fun z => ENNReal.ofReal
      (min ‖capField P.pinwheelCompletion δ z‖ (s ^ 2) ^ 2)) :=
    (((field_regular hd hp hs).1.norm.min continuous_const).pow 2).measurable.ennreal_ofReal
  exact ((physical_volume d).lintegral_comp mm).le.trans (moment P hl waste large hp hs ps ss).2

end SquarePacking.Deficiency.WallPotential
