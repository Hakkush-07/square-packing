module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FamilyPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for an arbitrary uncovered set on a near-equality board
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans ThreeAngles FourAngles

variable {n : ℕ} {L δ σ : ℝ} {P : Packing (Fin n) L L}
    {ι : Type} [Fintype ι] {Q : ι → Tube P.pinwheelCompletion δ} {R : ι → Work}

/-- At most nine times the accuracy is left from the six lower bounds,
the upper bound on waste and the common charging error. -/
def WasteBound (Q : ι → Tube P.pinwheelCompletion δ) (R : ι → Work) (σ : ℝ) :=
  ∃ t > (0 : ℝ), 384 * t ≤ σ ∧ δ ≤ σ * t ∧
  ∀ ω : ι → Measure ℝ,
    (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ω i)) →
    ∀ D : ℝ, (∀ i, ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ D) →
    ∀ U : Set Point, MeasurableSet U → U ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ →
    ∀ B, GapCover P.pinwheelCompletion t U B →
    volume U ≤ ENNReal.ofReal (9 * σ * L ^ (3 / 5 : ℝ)) + ENNReal.ofReal (2 + σ) *
      ∑ i, reserve (Q i) (R i) (ω i) (Metric.cthickening (D + 3) (B (Q i).d))

theorem Priced.waste_bound {flag : ι → Bool} {W μ r ζ d ε : ℝ} {ν : ι → Measure ℝ}
    (source : Priced Q R flag W μ ε)
    (law : ∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i))
    (pe : 0 < L ^ (3 / 5 : ℝ)) (hε : ε ∈ Ioc 0 σ) (hz : ζ ≤ σ)
    (low : P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ))
    (cost : six Q R flag W μ ν / ENNReal.ofReal (L ^ (3 / 5 : ℝ)) ≤
      ENNReal.ofReal (2 * (P.waste / L ^ (3 / 5 : ℝ)) + ε))
    (bal : balanced Q R flag W μ ν r ζ d (L ^ (3 / 5 : ℝ))) :
    WasteBound Q R σ := by
  let E := L ^ (3 / 5 : ℝ)
  let F := six Q R flag W μ ν
  have div : F / ENNReal.ofReal E ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  have fin : F ≠ ∞ := by
    intro h
    apply div
    rw [h,ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  have sum := normalized_six Q R flag W μ ν ENNReal.toReal_nonneg
    (le_of_eq (ENNReal.ofReal_toReal div).symm)
  have bound : 2 * coefficientAt r - 6 * ζ ≤ normalized E F := by
    obtain ⟨_,v,h,t,u,m,p⟩ := bal
    apply le_trans _ sum
    change 2 * (10 / 3 * optimizer r) - 6 * ζ ≤ _
    linarith only [(abs_lt.mp v).1,(abs_lt.mp h).1,(abs_lt.mp t).1,(abs_lt.mp u).1,
      (abs_lt.mp m).1,(abs_lt.mp p).1]
  have cap : 2 * (P.waste / E) + ε ≤ normalized E F + 9 * σ := by
    linarith only [bound,(div_le_iff₀ pe).mpr low,hε.2,hz]
  have cmp : ENNReal.ofReal ((2 * (P.waste / E) + ε) * E) ≤
      F + ENNReal.ofReal (9 * σ * E) := by
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right cap pe.le)).trans
    unfold normalized
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal pe.le,add_mul,div_mul_cancel₀ _ pe.ne']
    exact (ENNReal.ofReal_add_le ..).trans_eq (by rw [ENNReal.ofReal_toReal fin])
  obtain ⟨t,pt,st,dt,priced⟩ := source
  refine ⟨t,pt,st.trans hε.2,dt.trans (mul_le_mul_of_nonneg_right hε.2 pt.le),?_⟩
  intro ω time D wide U mu empty B cover
  apply ENNReal.le_of_add_le_add_left fin
  apply (priced _ ν ω law time D wide U mu empty B cover).trans
  rw [← add_assoc]
  exact add_le_add cmp (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith [hε.2])) _)

/-- Relabelling a window never changes the physical reserve. -/
theorem WasteBound.reindex {β : Type} [Fintype β]
    {T : β → Tube P.pinwheelCompletion δ} {V : β → Work}
    (bound : WasteBound Q R σ) (e : β ≃ ι)
    (same : ∀ i, Q (e i) = T i ∧ R (e i) = V i) : WasteBound T V σ := by
  obtain ⟨t,pt,st,dt,price⟩ := bound
  refine ⟨t,pt,st,dt,?_⟩
  intro ω law D wide U mu empty B cover
  have time : ∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last ((ω ∘ e.symm) i) := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simpa only [(same j).1,(same j).2,Function.comp_apply,e.symm_apply_apply] using law j
  have size : ∀ i, ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ D := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simpa only [(same j).1,(same j).2] using wide j
  have result := price _ time D size U mu empty B cover
  rw [← Equiv.sum_comp e] at result
  apply result.trans_eq
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [(same i).1,(same i).2,Function.comp_apply,e.symm_apply_apply]

end SquarePacking.WastedSpace.SharpWaste.Gap
