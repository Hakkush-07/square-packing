module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnStrip
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorbing the lost strips and the buffer into the two variation estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Typical

variable {p q x w l u S D θ η τ ζ σ W M : ℝ}

theorem buffer_scaled (hx : 1 ≤ x) (pw : 0 < w)
    (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (height : p * x ^ 6 ≤ D)
    (sn : 0 ≤ σ) (scale : σ * x ^ 12 ≤ θ * w)
    (big : x ^ 3 ≤ θ * w) (raw : Classical.choose raw_total * M ≤ x ^ 3)
    (nw : 0 ≤ W) (waste : W ≤ M * x ^ 18) :
    bufferMass p (q * (1 / x ^ 6)) x σ W ≤
      ENNReal.ofReal w * ENNReal.ofReal ((2 + D) * θ * x ^ 18) := by
  have px := zero_lt_one.trans_le hx
  have pc := (Classical.choose_spec raw_total).1
  have gap := sub_pos.mpr sep
  have le : (p - 2 * (q * (1 / x ^ 6))) * x ^ 6 ≤ D :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans height
  have pd : 0 ≤ D := le_trans (by positivity) le
  have bill : Classical.choose raw_total * W ≤ x ^ 21 :=
    (mul_le_mul_of_nonneg_left waste pc.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right raw (pow_nonneg px.le 18)])
  have second := mul_le_mul le scale (by positivity) pd
  unfold bufferMass
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul gap.le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul pw.le]
  apply ENNReal.ofReal_le_ofReal
  linarith only [bill,mul_le_mul_of_nonneg_right second (pow_nonneg px.le 18),
    mul_le_mul_of_nonneg_right big (pow_nonneg px.le 18)]

theorem strip_scaled (hx : 1 ≤ x) (pt : 0 < θ) (st : θ ≤ 1) (large : 1 / θ ≤ x)
    (ns : 0 ≤ S) (nh : η ∈ Icc 0 θ) (nz : ζ ∈ Icc 0 θ) (pw : 0 < w)
    (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (height : p * x ^ 6 ≤ D)
    (len : (S - θ) * x ^ 24 ≤ u - l) (time : τ ≤ θ * w) (wall : 4 ≤ θ * w)
    {c flux cost : ℝ≥0∞} (lost : c + 2 * flux ≤ ENNReal.ofReal (θ * x ^ 24))
    (buf : bufferMass p (q * (1 / x ^ 6)) x σ W ≤
      ENNReal.ofReal w * ENNReal.ofReal ((2 + D) * θ * x ^ 18))
    (paid : ENNReal.ofReal w * cost ≤ returnLoss p q x S η ζ w σ W) :
    stripLoss p q x S η w τ l u (η * x ^ 24) c flux / ENNReal.ofReal w + cost ≤
      ENNReal.ofReal ((highFactor S D + 2 * (2 + D)) * θ * x ^ 18) := by
  have px := zero_lt_one.trans_le hx
  have pp : 0 < p := lt_of_le_of_lt (by positivity) sep
  have pd : 0 ≤ D := le_trans (by positivity) height
  have sample : ENNReal.ofReal ((S - 20 * η - 2 * θ) * x ^ 24) ≤
      ENNReal.ofReal (u - l - 20 * (η * x ^ 24)) - (c + 2 * flux) := by
    apply le_trans _ (tsub_le_tsub_left lost _)
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [len])
  have lo := mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (by linarith only [time,wall] : (4 - 4 * θ) * w ≤ 4 * w - 2 * (τ + 4)))
    (ENNReal.ofReal (p - 2 * (q * (1 / x ^ 6))))) sample
  have mesh := mesh_scaled hx pt st large ns nh ⟨pt.le,le_rfl⟩ nz pw nq sep height
  have high : 0 ≤ highFactor S D := by unfold highFactor; positivity
  have ne := (ENNReal.ofReal_pos.mpr pw).ne'
  apply (ENNReal.mul_le_mul_iff_right ne ENNReal.ofReal_ne_top).mp
  rw [mul_add,ENNReal.mul_div_cancel ne ENNReal.ofReal_ne_top]
  apply (add_le_add le_rfl paid).trans
  unfold returnLoss
  rw [← add_assoc]
  apply le_trans _ ((add_le_add mesh (mul_le_mul_right buf 2)).trans ?_)
  · exact add_le_add (add_le_add (tsub_le_tsub_left lo _) le_rfl) le_rfl
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul pw.le,
    ← ENNReal.ofReal_mul pw.le,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul pw.le]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
