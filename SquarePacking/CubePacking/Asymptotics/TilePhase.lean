module

public import SquarePacking.HypercubePacking.WallFrame
public import SquarePacking.Transport.GridPhase
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Transport of a period-one phase inside a rotated cube -/

public section
noncomputable section

namespace SquarePacking.HypercubePacking.UnitCube

/-- The phase argument xᵢ − r_Q(x), with the intrinsic normal signed toward eᵢ. -/
def phaseArgument (q : UnitCube 3) (i j : Fin 3) (p : Point 3) : ℝ :=
  p i - (q.inwardSign i j * q.coord p j + 1 / 2)

/-- On either end face, every period-one profile matches the phase at the physical
wall coordinate. The Fourier phase is one example. -/
theorem phaseArgument_on_end {E : Type*} (P : ℝ → E) (hP : Function.Periodic P 1)
    (q : UnitCube 3) (i j : Fin 3) (p : Point 3) (hend : |q.coord p j| = 1 / 2) :
    P (q.phaseArgument i j p) = P (p i) := by
  have hs : |q.inwardSign i j * q.coord p j| = 1 / 2 := by
    rw [abs_mul, q.abs_inwardSign, one_mul, hend]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hs with h | h
  · have he : q.phaseArgument i j p + 1 = p i := by unfold phaseArgument; linarith
    exact (hP (q.phaseArgument i j p)).symm.trans (congrArg P he)
  · congr 1
    unfold phaseArgument
    linarith

/-- The phase drifts along an intrinsic unit segment at precisely the rate
cos(α) − 1. -/
theorem phaseArgument_along_axis (q : UnitCube 3) (i j : Fin 3) (p : Point 3) (t : ℝ) :
    q.phaseArgument i j (p + t • q.inwardAxis i j) =
      q.phaseArgument i j p + t * (|q.heightRow i j| - 1) := by
  have h : q.coord (p + t • q.inwardAxis i j) j = q.coord p j + t * q.inwardSign i j := by
    rw [q.coord_add_smul]
    simp [inwardAxis]
  simp only [phaseArgument, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q.inwardAxis_height, h]
  linear_combination -t * q.inwardSign_sq i j

/-- The smooth interior derivative used in the phase-divergence estimate, for
real or complex profiles and any constant tile cutoff. -/
theorem hasDerivAt_transported_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : UnitCube 3) (i j : Fin 3) (p : Point 3) (P : ℝ → E) {v : E}
    (hd : HasDerivAt P v (q.phaseArgument i j p)) (cutoff : ℝ) :
    HasDerivAt (fun t : ℝ => cutoff • P (q.phaseArgument i j (p + t • q.inwardAxis i j)))
      ((cutoff * (|q.heightRow i j| - 1)) • v) 0 := by
  let m := |q.heightRow i j| - 1
  let b := q.phaseArgument i j p
  have hlin : HasDerivAt (fun t : ℝ => b + t * m) m 0 := by
    simpa only [Pi.add_def, id_eq, zero_add, one_mul] using
      HasDerivAt.add (hasDerivAt_const (0 : ℝ) b) ((hasDerivAt_id (0 : ℝ)).mul_const m)
  have hd' : HasDerivAt P v (b + (0 : ℝ) * m) := by simpa [b] using hd
  simp_rw [phaseArgument_along_axis]
  simpa only [Function.comp_def, Pi.smul_def, m, b, smul_smul] using
    (hd'.scomp 0 hlin).const_smul cutoff

end SquarePacking.HypercubePacking.UnitCube
