module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LineExceptions
import Mathlib.Tactic.Linarith

/-! # Local proportions of excluded labels at displacement nodes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- At a fixed block scale, test the largest needed neighborhood once.
The same exception controls any later subset of each neighborhood. -/
theorem near_labels {U : Set ℝ} (mu : MeasurableSet U) {r e D : ℝ}
    (pe : 0 < e)
    (cost : ENNReal.ofReal (2 * r) * volume U ≤ ENNReal.ofReal e * ENNReal.ofReal D) :
    OffLines D (fun y => volume (U ∩ Icc (y - r) (y + r)) ≤ ENNReal.ofReal e) := by
  let S := {p : Point | p.1 ∈ U ∧ |p.1 - p.2| ≤ r}
  have ms : MeasurableSet S := (mu.preimage measurable_fst).inter
    (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)
  have section' (x : ℝ) : volume (Prod.mk x ⁻¹' S) =
      U.indicator (fun _ => ENNReal.ofReal (2 * r)) x := by
    by_cases hx : x ∈ U
    · have eq : Prod.mk x ⁻¹' S = Icc (x - r) (x + r) := by
        ext y
        change (x ∈ U ∧ |x - y| ≤ r) ↔ _
        rw [and_iff_right hx,abs_le,mem_Icc]
        constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
      rw [indicator_of_mem hx,eq,Real.volume_Icc,show x + r - (x - r) = 2 * r by ring]
    have empty : Prod.mk x ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun _ h => hx h.1
    rw [indicator_of_notMem hx,empty,measure_empty]
  have area : volume S ≤ ENNReal.ofReal e * ENNReal.ofReal D := by
    rw [Measure.volume_eq_prod,Measure.prod_apply ms,lintegral_congr section',
      lintegral_indicator mu,setLIntegral_const]
    exact cost
  obtain ⟨V,mv,cv,test⟩ := OffLines.rows ms pe area
  refine ⟨V,mv,cv,fun y hy => (measure_mono ?_).trans (test y hy)⟩
  intro x hx
  exact ⟨hx.1,abs_le.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
