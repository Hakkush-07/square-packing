module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TickPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit losses in the transverse estimate
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

/-- Normalized losses before subtraction. This form also works when
the bound on the remaining sample length is negative. -/
def RestartEstimate (p q x w S η ζ : ℝ) (I : ℝ≥0∞) :=
  let C := p - 2 * (q * (1 / x ^ 6))
  4 * (ENNReal.ofReal ((1 - 4 * ζ) * (C * w)) *
    ENNReal.ofReal ((S - 54 * η - 9 * ζ) * x ^ 24)) ≤
    ENNReal.ofReal (1 + 4 * ζ) * ((1 + ENNReal.ofReal (4 * ζ)) *
      (I + 12 * (ENNReal.ofReal C * (ENNReal.ofReal w * ENNReal.ofReal (ζ * x ^ 24)))))


/-- The coefficient lost from 4S is linear in the two allowances.
In the mesh application η = 10(S + 1)/m and ζ = 1/m. -/
def restartFloor (p q x w S η ζ : ℝ) :=
  ENNReal.ofReal (((4 - 48 * ζ) * S - 216 * η - 48 * ζ) *
    ((p - 2 * (q * (1 / x ^ 6))) * w * x ^ 24))

private theorem floor_scale {ζ η S : ℝ} (nz : 0 ≤ ζ) (nh : 0 ≤ η) (ns : 0 ≤ S) :
    (1 + 4 * ζ) * ((1 + 4 * ζ) * ((4 - 48 * ζ) * S - 216 * η - 36 * ζ)) ≤
      4 * (1 - 4 * ζ) * (S - 54 * η - 9 * ζ) := by
  have h : 0 ≤ (320 * ζ ^ 2 + 768 * ζ ^ 3) * S +
      (12 * ζ + 16 * ζ ^ 2) * (216 * η + 36 * ζ) := by positivity
  linarith only [h]

private theorem invert_test {C w R S η ζ : ℝ} {I : ℝ≥0∞}
    (nc : 0 ≤ C) (nw : 0 ≤ w) (nr : 0 ≤ R) (nz : 0 ≤ ζ) (sz : ζ ≤ 1 / 4)
    (nh : 0 ≤ η) (ns : 0 ≤ S)
    (test : 4 * (ENNReal.ofReal ((1 - 4 * ζ) * (C * w)) *
        ENNReal.ofReal ((S - 54 * η - 9 * ζ) * R)) ≤
      ENNReal.ofReal (1 + 4 * ζ) * ((1 + ENNReal.ofReal (4 * ζ)) *
        (I + 12 * (ENNReal.ofReal C * (ENNReal.ofReal w * ENNReal.ofReal (ζ * R)))))) :
    ENNReal.ofReal (((4 - 48 * ζ) * S - 216 * η - 48 * ζ) * (C * w * R)) ≤ I := by
  have nd : 0 < 1 + 4 * ζ := by positivity
  have pd := (ENNReal.ofReal_pos.mpr nd).ne'
  have tax : ENNReal.ofReal (12 * (C * (w * (ζ * R)))) =
      12 * (ENNReal.ofReal C * (ENNReal.ofReal w * ENNReal.ofReal (ζ * R))) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12),
      ENNReal.ofReal_mul nc,ENNReal.ofReal_mul nw]
    norm_num
  rw [show ((4 - 48 * ζ) * S - 216 * η - 48 * ζ) * (C * w * R) =
    ((4 - 48 * ζ) * S - 216 * η - 36 * ζ) * (C * w * R) -
      12 * (C * (w * (ζ * R))) by ring,ENNReal.ofReal_sub _ (by positivity),
    tsub_le_iff_right,tax,← ENNReal.mul_le_mul_iff_right pd ENNReal.ofReal_ne_top,
    ← ENNReal.mul_le_mul_iff_right pd ENNReal.ofReal_ne_top]
  have eq : 1 + ENNReal.ofReal (4 * ζ) = ENNReal.ofReal (1 + 4 * ζ) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
  rw [eq] at test
  apply le_trans _ test
  have l : 0 ≤ (1 - 4 * ζ) * (C * w) :=
    mul_nonneg (by linarith only [sz]) (by positivity)
  rw [← ENNReal.ofReal_mul nd.le,← ENNReal.ofReal_mul nd.le,← ENNReal.ofReal_mul l,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right (floor_scale nz nh ns)
    (by positivity : 0 ≤ C * w * R)]

theorem RestartEstimate.lower {p q x w S η ζ : ℝ} {I : ℝ≥0∞}
    (test : RestartEstimate p q x w S η ζ I)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (nw : 0 ≤ w) (nz : 0 ≤ ζ) (sz : ζ ≤ 1 / 4)
    (nh : 0 ≤ η) (ns : 0 ≤ S) :
    restartFloor p q x w S η ζ ≤ I :=
  invert_test (sub_pos.mpr sep).le nw (by positivity : 0 ≤ x ^ 24) nz sz nh ns test

end SquarePacking.WastedSpace.SharpWaste.Gap
