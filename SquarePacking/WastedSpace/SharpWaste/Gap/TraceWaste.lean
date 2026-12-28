module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceRegion
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceDeviation
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local waste from the sampled horizontal readings -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

namespace TraceGrid

/-- Board-wide estimates fixed before choosing the observation windows.
The displacement w for the variation test can differ from the mesh step.
A₀ bounds the exceptional area in the tubes, excluding the leaf error. -/
def WasteControl (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work)
    (p q S σ d Z' A₀ B₀ : ℝ) :=
  ∃ η w ε ζ θ : ℝ, RunBudget f R p q S σ η ∧ 0 ≤ σ ∧ 0 ≤ θ ∧ 0 ≤ A₀ ∧
    2 * (q * (1 / x ^ 6)) < p ∧ 0 < w ∧ w + (3 * x ^ 2 + 3) ≤ d / 4 ∧
    (∀ j, longFloor p q x w S η ε ≤ longDifference f R j p q w ∧
      restartFloor p q x w S η ζ ≤ restartDifference f R j p q w) ∧
    (∀ j, (∫⁻ u, lineFlux ((axis j).sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) u) ≤ ENNReal.ofReal (x ^ 24)) ∧
    2 * (p - 2 * (q * (1 / x ^ 6))) * (A₀ + σ * x ^ 36) ≤ w * (θ * L ^ (3 / 5 : ℝ)) ∧
    fieldLoss x p q w S η ε ζ ≤ ENNReal.ofReal w * ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ)) ∧
    bandCost x p σ (13 * Z' + x ^ 24) 0 ≤ ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ)) ∧
    (9 * σ + 8 * (2 + σ) * θ) * L ^ (3 / 5 : ℝ) ≤ B₀

/-- Every selected family uses the same global budgets. The local
hypothesis concerns high readings on tubes, with no waste assumption. -/
theorem WasteControl.patches {d Z' A₀ B₀ β shift : ℝ} {I : Finset (ℕ × ℕ)}
    {Y : ℕ × ℕ → ℝ} {E X : Set Point}
    (control : WasteControl f R p q S σ d Z' A₀ B₀)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (dir : |shift| ≤ d) (small : 196 * |β| ≤ 1) (size : (I.card : ℝ) * (16 * d) ≤ Z')
    (me : MeasurableSet E) (area : volume E ≤ ENNReal.ofReal A₀)
    (mx : MeasurableSet X) (leaf : volume X ≤ ENNReal.ofReal (σ * x ^ 36))
    (read : ∀ i ∈ I, ∀ z ∈ tube d shift β i.2 (Y i), z ∉ E → z ∉ X →
      Agreement f R false p (q * (1 / x ^ 6)) (1 / x ^ 7) z.swap p) :
    ∃ V : Set Point, MeasurableSet V ∧
      volume (V ∩ (⋃ j, (P.pinwheelCompletion j).closedTile)ᶜ) ≤ ENNReal.ofReal B₀ ∧
      ∀ i ∈ I, (patch d shift β i.2 (Y i)).outer ⊆ V := by
  obtain ⟨η,w,ε,ζ,θ,run,ns,nt,na,sep,pw,fit,lower,flow,osc,loss,low,price⟩ := control
  obtain ⟨V,mv,inside,cover,sub⟩ := observation_region dir small pw.le fit I Y
  have hx := run.2.2.2.2.2.2.2.2.1
  have charge := (measure_union_le E X).trans (add_le_add area leaf)
  rw [← ENNReal.ofReal_add na (by positivity)] at charge
  have agree (z) (hz : z ∈ Metric.cthickening w (marginRegion x V)) (out : z ∉ E ∪ X) :
      Agreement f R false p (q * (1 / x ^ 6)) (1 / x ^ 7) z.swap p := by
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (sub hz)
    exact read i hi z hit (fun h => out (.inl h)) (fun h => out (.inr h))
  let c := p - 2 * (q * (1 / x ^ 6))
  refine ⟨V,mv,?_,inside⟩
  apply le_trans _ (ENNReal.ofReal_le_ofReal price)
  apply run.observation_waste hl hp cap ns sep pw lower V mv I _ _ cover
    (fun j => if j then 0 else c) (fun j => if j then c else 0) nt _ loss
  · exact fun j => (column_bill hx pw.le fit size j (flow j)).trans low
  intro j
  have nc := sub_nonneg.mpr sep.le
  apply (high_deviation (me.union mx) sep agree j).trans
  apply (mul_le_mul_right charge _).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul pw.le]
  exact ENNReal.ofReal_le_ofReal osc

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
