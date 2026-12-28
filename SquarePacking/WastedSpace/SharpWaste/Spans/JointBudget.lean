module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JointSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Discharge the restart and selection conditions in the six-term reduction

The remaining tests may use the actual time measures, their common
six-term bound and the uniform section mass estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging FourAngles

namespace Joint

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

theorem stage_data (time : s + 5 ≤ r) :
    Parallel (windows f) ∧ (∀ i, ∃ q B, (windows f i).Scaled q K J A ρ ξ D h B) ∧
      ∀ i, (windows f i).l + 2 ≤ (windows f i).r - 3 := by
  refine ⟨parallel f,fun i => (f i.1).scaled i.2,?_⟩
  intro i
  have width : (windows f i).l + 5 ≤ (windows f i).r := (f i.1).room time i.2
  linarith

theorem samples {spec : Specification} {a ε E u μ : ℝ}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pw : 0 < W) (pe : 0 < e) (pn : 0 < N) (nk : 0 ≤ k) (pad : 1 ≤ 3 * U)
    (nz : 0 ≤ Z) (pg : 0 < γ) (sg : γ ≤ 1 / 10) (start : s ≤ -4) (stop : L + 5 ≤ r)
    (scale : 0 < E) (low : P.waste / E ≤ spec.bound)
    (err : max (multiplier (1 - 5 * γ) γ u - 2) 0 * spec.bound +
      25 * (2 * (diskArea 200).toReal * spec.bound) * (k / N) ≤ ε)
    {R : Index f → Work} (near : ∀ i, Adjusted (windows f i) (R i))
    {η κ : ℝ} (ready : ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (spans : ∀ ν : Index f → Measure ℝ,
      (∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν i)) →
      six (windows f) R (long f) W μ ν / ENNReal.ofReal E ≤
        ENNReal.ofReal (2 * (P.waste / E) + ε) →
      ∀ d, SectionBound (shortSet (windows f) (long f) d) (windows f) R
        ((Z + 2 * (3 * U)) * (2 * k * e)) →
        spec.test P (windows f) R (long f) W μ ν d a ε E) :
    Samples P (windows f) R a ε E u spec := by
  have nc := (div_nonneg (P.waste_nonneg hl hl) scale.le).trans low
  refine ⟨Bool,inferInstance,long f,1 - 5 * γ,γ,W,e,k,N,
    2 * (diskArea 200).toReal * spec.bound,μ,fun j => (f j).batch,nk,pe,pn,
    by positivity,selection f pw.le pg sg start stop near,?_,
    ends f (by linarith) start stop near,err,?_⟩
  · rw [mul_assoc _ spec.bound]
    exact (charge f).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ scale).mp low)
      (by positivity))
  exact fun ν law bound d => spans ν law bound d
    (sections f hl hp hs pw pe nk pad nz pg sg start stop near ready d)

end Joint

end SquarePacking.WastedSpace.SharpWaste.Spans
