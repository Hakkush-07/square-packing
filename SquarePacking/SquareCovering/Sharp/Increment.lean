module

public import SquarePacking.SquareCovering.Sharp.PhaseRate
import Mathlib.Tactic.Linarith
import all SquarePacking.Transport.PhaseIntegral
import all SquarePacking.WastedSpace.SharpWaste.IntervalResidual

/-! # Integrating corrected phases along paths through overlapping tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

def tracked {v : Point → ℝ} (F : TransverseFlow v s) (t : Fin n → UnitSquare)
    (L δ H : ℝ) (d : TransportDirection) (y x : ℝ) :=
  fullPhase d (complete t L) (F.sectionPath y x) *
    gridPhase (sourceIntegral F x (source t L δ H d) y)

def pathDensity (t : Fin n → UnitSquare) (L K : ℝ) (d : TransportDirection) (z : Point) :=
  ENNReal.ofReal (charge t L K (d.physical z))

/-- The estimate holds up to and including end contacts, for any subinterval
of the time band. Each tile contributes at most two exceptional times. -/
theorem increment_in (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (small : δ ≤ 1 / 4)
    (hh : 0 ≤ H) (hd : H ≤ δ / 4)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (lr : l ≤ r) {y : ℝ} (jac : ∀ u ∈ Icc l r, 1 / 2 ≤ F.jacobian u y)
    (active : ∀ u ∈ Icc l r, ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ H)
    (avoid : ∀ u ∈ Icc l r, ∀ i,
      F.sectionPath y u ∉ (d.sectionTile (complete t L i)).lateralEdges)
    {W : Point → ℝ≥0∞} (major : ∀ u ∈ Icc l r, pathDensity t L K d (F.sectionPath y u) ≤
      W (F.sectionPath y u)) :
    ‖tracked F t L δ H d y r - tracked F t L δ H d y l‖ₑ ≤
      ENNReal.ofReal phaseFactor * (2 * F.weightedCost W y) := by
  let path := F.sectionPath y
  let q := d.sectionTile ∘ complete t L
  let z := tracked F t L δ H d y
  let V := fun u => sourceIntegral F u (source t L δ H d) y
  have cv := (source_continuous t L hp hs hh (by linarith) d).comp (F.continuous_sectionPath y)
  have dv (u) : HasDerivAt V (source t L δ H d (path u)) u :=
    (cv.integral_hasStrictDerivAt s u).hasDerivAt
  have cz : ContinuousOn z (Icc l r) := by
    intro u hu
    exact (((phase_continuous c hl opt (avoid u hu)).comp
      (F.continuous_sectionPath y).continuousAt).mul
      (continuous_gridPhase.continuousAt.comp (dv u).continuousAt)).continuousWithinAt
  let B := ⋃ i, (fun u => ((q i).coord (path u)).2) ⁻¹' ({-(1 / 2), 1 / 2} : Set ℝ)
  have vel (p) : ‖d.sectionVelocity (speed t L δ) p‖ ≤ 1 / 2 :=
    (velocity_norm t L hp d p).trans (by linarith)
  have count : B.Countable := countable_iUnion fun i => (countable_insert.mpr
    (countable_singleton _)).preimage (F.strictMono_forwardCoord vel (q i)
      ((d.abs_sectionTile_angle _).trans_le (complete t L i).inclination_le) y).injective
  have rate (u : ℝ) (hu : u ∈ Icc l r) (hb : u ∉ B) :
      DifferentiableAt ℝ z u ∧ ‖deriv z u‖ₑ ≤ ENNReal.ofReal phaseFactor * W (path u) := by
    have reg (i) (hit : path u ∈ (q i).closedTile) : path u ∈ (q i).openTile := by
      have he : ((q i).coord (path u)).2 ∉ ({-(1 / 2), 1 / 2} : Set ℝ) :=
        fun he => hb (mem_iUnion.mpr ⟨i, he⟩)
      have side : |((q i).coord (path u)).1| < 1 / 2 := lt_of_le_of_ne (abs_le.mpr hit.1)
        fun e => avoid u hu i (((q i).mem_lateralEdges_iff _).mpr ⟨e, abs_le.mpr hit.2⟩)
      exact ⟨abs_lt.mp side, lt_of_le_of_ne hit.2.1 (fun e => he (Or.inl e.symm)),
        lt_of_le_of_ne hit.2.2 (fun e => he (Or.inr e))⟩
    obtain ⟨diff, bound⟩ := phase_derivative c hl opt hk h hp hs hh hd F y u (dv u)
      (active u hu) reg
    refine ⟨diff, ?_⟩
    apply le_trans _ (mul_le_mul_right (major u hu) _)
    unfold pathDensity
    rw [← ofReal_norm, ← ENNReal.ofReal_mul phaseFactor_nonneg]
    exact ENNReal.ofReal_le_ofReal bound
  have inc := increment_le_of_countable cz count rate lr
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at inc
  exact inc.trans (mul_le_mul_right (local_occupation F W jac) _)

theorem increment (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (small : δ ≤ 1 / 4)
    (hh : 0 ≤ H) (hd : H ≤ δ / 4)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (lr : l ≤ r) {y : ℝ} (jac : ∀ u ∈ Icc l r, 1 / 2 ≤ F.jacobian u y)
    (active : ∀ u ∈ Icc l r, ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ H)
    (avoid : ∀ u ∈ Icc l r, ∀ i,
      F.sectionPath y u ∉ (d.sectionTile (complete t L i)).lateralEdges) :
    ‖tracked F t L δ H d y r - tracked F t L δ H d y l‖ₑ ≤
      ENNReal.ofReal phaseFactor * (2 * F.weightedCost (pathDensity t L K d) y) := by
  exact increment_in c hl opt hk h hp hs small hh hd F lr jac active avoid fun _ _ => le_rfl

end SquarePacking.SquareCovering.Sharp
