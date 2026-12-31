module

public import SquarePacking.SquareCovering.Sharp.WindowDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single charge for all observation times in a material window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ H K s l r a b : ℝ}
  {d : TransportDirection}

/-- The full phase can have norm greater than one on overlaps. -/
def phaseCap := 1 + 2 * (localCount 1).toReal

def tracePhase (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (u x : ℝ) :=
  fullPhase d (complete t L) (x, u)

theorem trace_measurable (t : Fin n → UnitSquare) (L : ℝ)
    (d : TransportDirection) (u : ℝ) : Measurable (tracePhase t L d u) :=
  (measurable_fullPhase ..).comp (measurable_id'.prodMk measurable_const)

theorem trace_norm (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) (u x : ℝ) : ‖tracePhase t L d u x‖ ≤ phaseCap :=
  phase_bound c hl opt _ _

def windowFactor (K : ℝ) := (errorCost K).toReal +
  (2 * phaseDiameter + (phaseCap + 1)) * (40 * kernelVariation * K)

/-- On labels where the Jacobian falls below one half, its accumulated
variation pays for the full phase diameter. Elsewhere we charge the actual
phase error. The bound also includes the change of variables at the target. -/
theorem window_residual_cost (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (small : δ ≤ 1 / 4) (hh : 0 ≤ H) (hd : H ≤ δ / 4)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (ab : a ≤ b) (time : l + 2 ≤ r) (anchor : s ∈ Icc l r)
    (wide : ∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b)
    (active : ∀ z ∈ sweptRegion F a b l r, ‖vector t L δ (d.physical z)‖ ≤ H) :
    let B := Restart.swept F (density t L 200 ∘ d.physical) a b l r
    let P := tracePhase t L d
    ∃ D : ℝ → ℝ, IntegrableOn D (Icc a b) ∧ (∫ y in Icc a b, D y) ≤ windowFactor K * B ∧
      ∀ u ∈ Icc l r, ∀ y ∈ Icc a b,
        pathResidual (P s) (P u) (F.position u) (sourceIntegral F u (source t L δ H d)) y +
          (phaseCap + 1) * |F.jacobian u y - 1| ≤ D y := by
  intro B P
  have cv := (flow c hl h hp hs d).1
  have vel (p) : ‖d.sectionVelocity (speed t L δ) p‖ ≤ 1 :=
    (velocity_norm t L hp d p).trans (by linarith)
  have lr := anchor.1.trans anchor.2
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b lr
  obtain ⟨U, mu, size, near⟩ := window_mass t L d F vel ab time wide
  let G := stableLabels F a b l r
  have loc (y) (hy : y ∈ G) (u) (hu : u ∈ Icc l r) : F.sectionPath y u ∈ sweptRegion F a b l r :=
    ⟨hu, (F.strictMono_position u).monotone.mapsTo_Icc hy.1⟩
  obtain ⟨R, _, ir, nr, total, step⟩ := residual_in c hl opt hk h hp hs small hh hd F
    (measurable_stableLabels F cv a b l r) (fun _ hy => hy.2)
    (fun y hy u hu => active _ (loc y hy u hu)) mu nb size
    (fun y hy u hu => near _ (loc y hy u hu))
  obtain ⟨J, ij, nj, mass, jac⟩ := window_distortion F cv a b anchor
  let A := 2 * phaseDiameter + (phaseCap + 1)
  have nd : 0 ≤ phaseDiameter := by unfold phaseDiameter; positivity
  have nc : 0 ≤ phaseCap + 1 := by unfold phaseCap; positivity
  refine ⟨_, ir.integrableOn.add (ij.const_mul A), ?_, ?_⟩
  · rw [integral_add' ir.integrableOn (ij.const_mul A), integral_const_mul, mass,
      windowFactor, add_mul (errorCost K).toReal, mul_assoc (2 * phaseDiameter + (phaseCap + 1))]
    exact add_le_add ((setIntegral_le_integral ir (ae_of_all _ nr)).trans total)
      (mul_le_mul_of_nonneg_left (window_distortion_cost c hl hk h hp hs F ab lr) (by positivity))
  intro u hu y hy
  have val : ‖tracked F t L δ H d y u - tracked F t L δ H d y s‖ ≤
      R y + 2 * phaseDiameter * J y := by
    by_cases good : ∀ z ∈ Icc l r, 1 / 2 ≤ F.jacobian z y
    · exact (step y ⟨hy, good⟩ s anchor u hu).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (nj y)))
    push Not at good
    obtain ⟨z, hz, bad⟩ := good
    have low : 1 / 2 ≤ J y := by linarith only [bad, (abs_le.mp (jac z hz y)).1]
    apply (tracked_difference c hl opt F d y s u).trans
    linarith only [nr y, mul_le_mul_of_nonneg_left low nd]
  simp only [tracked, sourceIntegral, intervalIntegral.integral_same, gridPhase_zero, mul_one,
    TransverseFlow.sectionPath, F.initial] at val
  rw [Pi.add_apply, show A * J y = 2 * phaseDiameter * J y + (phaseCap + 1) * J y from
    add_mul _ _ _, ← add_assoc]
  exact add_le_add val (mul_le_mul_of_nonneg_left (jac u hu y) nc)

end SquarePacking.SquareCovering.Sharp
