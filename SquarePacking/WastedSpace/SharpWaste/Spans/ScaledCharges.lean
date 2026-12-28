module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JumpBudget
public import SquarePacking.WastedSpace.SharpWaste.Spans.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalized charges for one span

All powers left after division are nonnegative powers of the
reciprocal scale. The two limits first send y and then s to zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

/-- y is the reciprocal of the board scale x. The same small s is
used for the shift fraction, jump cutoff and relative slack. -/
def scaledRate (y T η size Z k M : ℝ) :=
  4 * ((Z*y + 6*y^22) * (2*k) * (4 * T / η) +
    2*k*y^6 * (fluxFactor*M) + 2*k*(4*y)*size)

def scaledArea (y s k C U M : ℝ) :=
  ((6*y^10 + 3*y^12) * C * ((diskArea 200).toReal * M) + k*U*y^2) / s

def scaledEndpoint (y s k C U M : ℝ) :=
  2 * scaledArea y s k C U M + 8*y * (lineFactor*M) + 2*k*y^6 * (fluxFactor*M)

def scaledJump (y s B T η size Z k C U M N : ℝ) :=
  ((1 + 4*(B*y^6)) * (N + scaledRate y T η size Z k M + 4*scaledEndpoint y s k C U M)
    + (2*s*(18*lineFactor*M) + 2*B*10*size*y^12 / s)) / 2

def profilePrice (y s B size M P : ℝ) :=
  size*y + (1+B*y^6) * (P / 2 + 2*s*((diskArea 200).toReal*M))

def separateEnergy (d u y s B size V M A P J : ℝ) :=
  A * (A / d * profilePrice y s B size M P +
    ((u / 8 + s / 2)*J + ((2*s + 2*B^3*y^12) * (18*lineFactor*M) +
      B * (2*(1+4*B*y^6)*s*M + (1+B*y^6)*(2*y^10+2*y^12)*V*((diskArea 200).toReal*M) / s))
    + ((4*B*y^6 + y^2) / 4 * size / s + 4*s*A*B*(18*lineFactor*M))))

def scaledEnergy (y s B size V M A P J : ℝ) :=
  separateEnergy (distance A) (distance A) y s B size V M A P J

def separateLimit (d u s B M A P N : ℝ) :=
  A * (A / d * (P / 2 + 2*s*((diskArea 200).toReal*M)) +
    ((u / 8 + s / 2)*((N + 2*s*(18*lineFactor*M)) / 2) +
    (2*s * (18*lineFactor*M) + B * (2*s*M)) + 4*s*A*B*(18*lineFactor*M)))

def limitingEnergy (s B M A P N : ℝ) :=
  separateLimit (distance A) (distance A) s B M A P N

theorem scaledJump_nn {y s B T η size Z k C U M N : ℝ}
    (ny : 0 ≤ y) (ps : 0 < s) (nb : 0 ≤ B) (pt : 0 < T) (ph : 0 < η)
    (ns : 0 ≤ size) (nz : 0 ≤ Z) (nk : 0 ≤ k) (nc : 0 ≤ C) (nu : 0 ≤ U)
    (nm : 0 ≤ M) (nn : 0 ≤ N) : 0 ≤ scaledJump y s B T η size Z k C U M N := by
  have l := lineFactor_pos
  have f := fluxFactor_pos
  unfold scaledJump scaledRate scaledEndpoint scaledArea
  positivity

end SquarePacking.WastedSpace.SharpWaste.Spans
