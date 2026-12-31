module

public import SquarePacking.SquareCovering.Sharp.SpanBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The endpoint, mask and return errors in units of the span length -/

@[expose] public section
noncomputable section

open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste.Spans

def maskFactor (M u B T S : ℝ) := 4 * M / u + B + 8 * T * S

def priceFactor (M u B T S : ℝ) := 4 * maskFactor M u B T S + 4 * (2 + 7 * B)

def jumpFactor (M u B T S : ℝ) := 5 * priceFactor M u B T S / 2 + 18 * B + 20

variable {B S T M u e X p w δ Z D σ b H : ℝ} {area flux lines size : ℝ≥0∞}

theorem mask_error (pb : 0 < B) (ps : 0 < S) (pt : 0 < T) (pm : 0 < M) (pu : 0 < u)
    (pe : 0 < e) (px : 0 < X) (pw : 0 < w) (pd : 0 < δ) (nz : 0 ≤ Z) (nd : 0 < D)
    (sd : δ ≤ w) (sk : 2 * (T * e) ≤ w) (sz : Z ≤ w * X)
    (ss : 4 * σ / (u * D) ^ 2 ≤ S * (X / e)) (cf : flux ≤ ENNReal.ofReal (B * X)) :
    maskCost Z (2 * (T * e)) δ (M * D) (u * D) σ flux ≤
      ENNReal.ofReal (maskFactor M u B T S * w * X) := by
  unfold maskCost
  apply le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_right cf _))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal ss) _))
  rw [show 4 * (M * D) / (u * D) = 4 * M / u by field_simp]
  simp (disch := positivity) only [← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  unfold maskFactor
  apply le_trans (b := w * X * (4 * M / u) + w * (B * X) +
    2 * (T * e) * (2 * w * 2) * (S * (X / e)))
  · gcongr
  · exact le_of_eq (by field_simp; ring)

theorem endpoint_error (pb : 0 < B) (pt : 0 < T) (pe : 0 < e) (px : 0 < X) (pp : 0 < p)
    (pw : 0 < w) (pd : 0 < δ) (nb : 0 ≤ b) (sd : δ ≤ w) (sk : 2 * (T * e) ≤ w) (sb : b ≤ w * p)
    (ca : area ≤ ENNReal.ofReal (w * p * X)) (cl : lines ≤ ENNReal.ofReal (B * X))
    (cf : flux ≤ ENNReal.ofReal (B * X)) :
    endpointPrice area lines flux (2 * (T * e)) (2 * δ) b p ≤
      ENNReal.ofReal ((2 + 7 * B) * w * p * X) := by
  unfold endpointPrice
  apply le_trans (b := ENNReal.ofReal (w * p * X) + ((ENNReal.ofReal (2 * (2 * δ * p)) +
    ENNReal.ofReal (2 * b)) * ENNReal.ofReal (B * X) + (ENNReal.ofReal (w * p * X) +
      ENNReal.ofReal (2 * (T * e)) * (ENNReal.ofReal p * ENNReal.ofReal (B * X)))))
  · gcongr
  simp (disch := positivity) only [← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right sd (show 0 ≤ p * B * X by positivity),
    mul_le_mul_of_nonneg_right sb (show 0 ≤ B * X by positivity),
    mul_le_mul_of_nonneg_right sk (show 0 ≤ p * B * X by positivity)]

theorem jump_error (pb : 0 < B) (ps : 0 < S) (pt : 0 < T) (pm : 0 < M) (pu : 0 < u)
    (pe : 0 < e) (px : 0 < X) (pp : 0 < p) (pw : 0 < w) (pd : 0 < δ)
    (nz : 0 ≤ Z) (nd : 0 < D) (nb : 0 ≤ b) (sd : δ ≤ w) (sk : 2 * (T * e) ≤ w)
    (sz : Z ≤ w * X) (ss : 4 * σ / (u * D) ^ 2 ≤ S * (X / e)) (sb : b ≤ w * p)
    (nh : 0 ≤ H) (sh : H ≤ 1)
    (ca : area ≤ ENNReal.ofReal (w * p * X)) (cl : lines ≤ ENNReal.ofReal (B * X))
    (cf : flux ≤ ENNReal.ofReal (B * X))
      (cs : ENNReal.ofReal (T * e) * size ≤ ENNReal.ofReal (w * p * X)) :
    jumpPrice H (T * e) w p (returnPrice Z (2 * (T * e)) δ (M * D) (u * D) σ b p 0 area lines flux)
      lines size / 2 ≤ ENNReal.ofReal (jumpFactor M u B T S * w * p * X) := by
  have mask := mask_error pb ps pt pm pu pe px pw pd nz nd sd sk sz ss cf
  have ends := endpoint_error pb pt pe px pp pw pd nb sd sk sb ca cl cf
  have m : 0 < maskFactor M u B T S := by unfold maskFactor; positivity
  have c : 0 < priceFactor M u B T S := by unfold priceFactor; positivity
  have fee : returnPrice Z (2 * (T * e)) δ (M * D) (u * D) σ b p 0 area lines flux ≤
      ENNReal.ofReal (priceFactor M u B T S * w * p * X) := by
    unfold returnPrice
    rw [zero_add]
    apply le_trans (b := ENNReal.ofReal p * (4 * ENNReal.ofReal (maskFactor M u B T S * w * X)) +
      4 * ENNReal.ofReal ((2 + 7 * B) * w * p * X))
    · gcongr
    simp (disch := positivity) only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
    exact le_of_eq (congrArg _ (by unfold priceFactor; ring))
  unfold jumpPrice
  rw [show 2 * ENNReal.ofReal (T * e) * ENNReal.ofReal 20 * size =
    2 * ENNReal.ofReal 20 * (ENNReal.ofReal (T * e) * size) by ac_rfl]
  apply le_trans (b := (ENNReal.ofReal (1 + 4 * H) *
    ENNReal.ofReal (priceFactor M u B T S * w * p * X) +
    (2 * ENNReal.ofReal w * (ENNReal.ofReal (18 * p) * ENNReal.ofReal (B * X)) +
      2 * ENNReal.ofReal 20 * ENNReal.ofReal (w * p * X))) / 2)
  · gcongr
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add, ← ENNReal.ofReal_div_of_pos]
  apply ENNReal.ofReal_le_ofReal
  unfold jumpFactor
  linarith only [mul_le_mul_of_nonneg_right sh
    (show 0 ≤ priceFactor M u B T S * w * p * X by positivity)]

end SquarePacking.SquareCovering.Sharp
