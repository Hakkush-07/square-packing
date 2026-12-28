module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MaterialExchange
import Mathlib.Tactic.Ring

/-! # Variation of the two observed intervals on a finite mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans
open scoped Interval

variable {ι : Type} {tile : ι → UnitSquare} {δ s : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
    {α : Type*} [Fintype α] {T : α → Tube tile δ} {U : α → Work}
    {long : α → Bool} {μ : α → Measure ℝ} {p b : ℝ}
    {w : Point → ℝ} {r L cut τ : ℝ} {G : TransverseFlow w r}

/-- Both spans together spend only one variation budget. Each
transition costs at most 8τ in measurement error, and the flux term
does not depend on the number of transitions. -/
theorem joint_variation (h : TransversePair F G)
    (speed : ∀ x t, ENNReal.ofReal |d.sectionVelocity (capVelocity tile δ) (x, t)| ≤
      lineFlux (d.sectionVelocity (capVelocity tile δ)) t)
    (sep : 2 * b < p)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (fin : ∀ i, SFinite ((T i).withEnds (U i) (μ i)))
    {a u : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a u)
    (A B : ℕ → Snapshot L cut τ)
    (read : ∀ i ∈ I,
      (A i).Reads (p - 2 * b) (fun x => restartField T U long d p b
        (d.physical (x, G.position x (a i)))) ∧
      (B i).Reads (p - 2 * b) (fun x => restartField T U long d p b
        (d.physical (x, G.position x (u i))))) :
    ENNReal.ofReal (p - 2 * b) *
      (∑ i ∈ I, ∑ side, (gainMass F G (A i) (B i) (a i) (u i) side +
        dropMass F G (A i) (B i) (a i) (u i) side)) ≤
      movingMeasure T U long μ d univ + ENNReal.ofReal (p - 2 * b) * 2 *
        (I.card * (4 * ENNReal.ofReal τ) + 26 *
          ∫⁻ t, lineFlux (d.sectionVelocity (capVelocity tile δ)) t) := by
  let c := ENNReal.ofReal (p - 2 * b)
  let cost := fun i y => leafJac F G (a i) y * leafFlips F G (A i) (B i) (a i) (u i) y
  let E := fun i => stepError F G (A i) (B i) (a i) (u i)
  let Z := restartField T U long d p b
  let W := fun y i => sampleWeight F G (a i) (u i) y
  let fee := fun i y => W y i * materialChange d F Z y
    (leafTime F G (a i) y) (leafTime F G (u i) y)
  have mc (i) : Measurable (cost i) := h.cost_measurable ..
  have me (i) : Measurable (E i) := h.error_measurable ..
  have paid : (∫⁻ y, ∑ i ∈ I, fee i y) ≤ movingMeasure T U long μ d univ := by
    have q := restart_partition (long := long) h.smooth sep law fin MeasurableSet.empty
      (h.separated ord) W (fun y i _ => h.safe_weight y (a i) (u i))
      (fun _ _ _ _ _ _ => notMem_empty _)
    rw [compl_empty] at q
    exact q
  have mE : Measurable (fun y => ∑ i ∈ I, E i y) :=
    Finset.measurable_fun_sum _ (fun i _ => me i)
  simp_rw [h.cost_eq]
  rw [← lintegral_finsetSum I (fun i _ => mc i),← lintegral_const_mul _
    (Finset.measurable_fun_sum _ (fun i _ => mc i))]
  apply le_trans _ (add_le_add paid (mul_le_mul_right (h.errors speed ord A B) _))
  rw [← lintegral_const_mul _ mE,← lintegral_add_right _
    (show Measurable (fun y => c * 2 * ∑ i ∈ I, E i y) from measurable_const.mul mE)]
  apply lintegral_mono
  intro y
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    h.charge_flips (Z := Z) (d := d) (read i hi).1 (read i hi).2 y

end SquarePacking.WastedSpace.SharpWaste.Gap
