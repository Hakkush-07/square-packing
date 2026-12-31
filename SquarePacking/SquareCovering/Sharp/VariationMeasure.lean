module

public import SquarePacking.SquareCovering.Sharp.FieldEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short variation on physical strips, including restart atoms -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α K C : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

def VariationLaw {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ)
    (ν : ↥I → Measure ℝ) :=
  ∀ i, TimeMeasure (shortValue F σ P K i) (P i).work.first (P i).work.last (ν i) ∧
    SFinite ((ribbons F σ P K i).withEnds (tasks P i) (ν i))

def shortVariation {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ)
    (ν : ↥I → Measure ℝ) : Measure Point :=
  ∑ i, (ribbons F σ P K i).physicalMass (tasks P i) (ν i)

theorem variation_law (fit : OnLife F P)
    (pieces : Pieces Finset.univ (ribbons F σ P K) (tasks P) .vertical K)
    (fin : ∀ i, BoundedVariationOn (shortValue F σ P K i)
      (Icc (P i).work.first (P i).work.last)) :
    ∃ ν, VariationLaw F σ P K ν := by
  choose ν law using fun i => time_measure (fit i).time
    (show Continuous (shortValue F σ P K i) from
      (pieces.data i (Finset.mem_univ _)).cont) (fin i)
  refine ⟨ν, fun i => ⟨law i, ?_⟩⟩
  have h := finite_ends (Q := ribbons F σ P K i) (R := tasks P i)
    (law i) (fit i).time (fit i).weight.pos (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin i))
  infer_instance

theorem physical_return {ν : ↥I → Measure ℝ} {Z : ℝ}
    (pieces : Pieces Finset.univ (ribbons F σ P K) (tasks P) .vertical K)
    (bound : Spans.SectionBound Finset.univ (ribbons F σ P K) (tasks P) Z)
    (law : VariationLaw F σ P K ν) (hp : 0 < δ) (nk : 0 ≤ K)
    (cv : ContDiff ℝ 1 (TransportDirection.vertical.sectionVelocity (speed t L δ)))
    {χ ψ φ g : ℝ → ℝ} {R : Set ℝ} (gate : Gate χ) (mr : MeasurableSet R)
    (supp : ∀ x ∉ R, χ x = 0) (pos : Mask ψ g) (neg : Mask φ g)
    (sep : ∀ y, ψ y + φ y ≤ 1) (mg : Measurable g) (h : ℝ) :
    let V := shortField F σ P K
    tested V F χ ψ h + tested V F χ φ (-h) ≤ ENNReal.ofReal |h| *
      (shortVariation F σ P K ν (zone .vertical R) +
        Spans.residual Z K (2 * δ)
          (TransportDirection.vertical.sectionVelocity (speed t L δ)) ψ φ g) := by
  have vel (p) : |TransportDirection.vertical.sectionVelocity (speed t L δ) p| ≤ 2 * δ := by
    simpa only [Real.norm_eq_abs] using velocity_norm t L hp .vertical p
  have key := pieces.opposite (μ := ν) cv (by positivity) vel gate mr supp pos neg sep mg
    nk bound (fun i _ => (law i).1) (fun i _ => (law i).2) h
  unfold shortVariation
  rw [sum_apply]
  exact (add_le_add (pieces.tested_le cv gate.toCut pos h)
    (pieces.tested_le cv gate.toCut neg (-h))).trans key

end SquarePacking.SquareCovering.Sharp
