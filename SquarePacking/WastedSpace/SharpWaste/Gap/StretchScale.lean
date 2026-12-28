module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical distortion cost at the packing scales -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans Real

variable {a x p L η τ : ℝ}

def stretchFactor (a : ℝ) := 144 * a ^ 2 + 768 * a

theorem stretch_factor_nonneg (pa : 0 ≤ a) : 0 ≤ stretchFactor a := by
  unfold stretchFactor
  positivity

theorem section_scale (hx : 1 ≤ x) (size : L = x ^ 30) (pa : 0 < a)
    (pp : 0 < p) (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (pn : 0 ≤ η) (pt : 0 ≤ τ) (unit : τ ≤ 1) :
    sectionAllowance L (η * x ^ 24) (τ * x ^ 12) p (4 * a / x ^ 12) ≤
      ENNReal.ofReal (stretchFactor a * x ^ 6 + 256 * a * η * x ^ 12) := by
  have px := zero_lt_one.trans_le hx
  have slow : (4 * p) ^ 2 ≤ 128 * a / x ^ 12 := by
    have h := pow_le_pow_left₀ (by positivity) tilt 2
    rw [mul_pow (2 : ℝ),Real.sq_sqrt (by positivity)] at h
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h])
  subst L
  unfold sectionAllowance
  apply (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal slow) _)).trans
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have bound : τ ≤ x ^ 6 := unit.trans (one_le_pow₀ hx)
  unfold stretchFactor
  field_simp
  norm_num
  linarith only [bound]

theorem transport_scale {n : ℕ} {δ J V W K d : ℝ} {P : Packing (Fin n) L L}
    (hx : 1 ≤ x) (size : L = x ^ 30) (pa : 0 < a) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pn : 0 ≤ η) (pt : 0 ≤ τ) (unit : τ ≤ 1)
    (nj : 0 ≤ J) (nv : 0 ≤ V) (nw : 0 ≤ W) (nk : 0 ≤ K) (clip : d ≤ 1)
    (mass : P.waste ≤ W * x ^ 18) {I : Finset ℕ} (count : I.card ≤ J * x ^ 12)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (V * P.waste)) :
    BandMesh.transportCost P δ (η * x ^ 24) (τ * x ^ 12) p (4 * a / x ^ 12) d K I ≤
      ENNReal.ofReal ((18 * J * stretchFactor a + (9 * V + 2 * phaseConstant * K) * W) *
        x ^ 18 + 4608 * J * a * η * x ^ 24) := by
  have px := zero_lt_one.trans_le hx
  have pc := phaseConstant_pos
  have ns := stretch_factor_nonneg pa.le
  have cost := section_scale hx size pa pp tilt pn pt unit
  have cap : ENNReal.ofReal d + 8 ≤ ENNReal.ofReal 9 :=
    (add_le_add (ENNReal.ofReal_le_ofReal clip) le_rfl).trans_eq (by norm_num)
  have index : (I.card : ℝ≥0∞) ≤ ENNReal.ofReal (J * x ^ 12) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal count
  unfold BandMesh.transportCost
  apply (add_le_add (mul_le_mul' cap
    (add_le_add (mul_le_mul' index (mul_le_mul_right cost _))
      (flux.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left mass nv)))))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left mass (show 0 ≤ phaseConstant * K by positivity))) _)).trans
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by norm_num; ring))

end SquarePacking.WastedSpace.SharpWaste.Gap
