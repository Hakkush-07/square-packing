module

public import SquarePacking.SquareCovering.Sharp.JumpError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of the two spans in units of the retained first moment -/

@[expose] public section
noncomputable section

open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

def spanFactor (M u B T S l : ℝ) :=
  4 * S + 5 * jumpFactor M u B T S + 4 * 18 * B + 12 * T + 5 * S / (4 * l)

def remainder (M u B T S l w : ℝ) :=
  spanFactor M u B T S l * w + 4 * (l * 100) * T * 18 * B

theorem span_error {B S T e X p w H d C μ j l : ℝ} {lines size joint approx jump : ℝ≥0∞}
    (pb : 0 < B) (ps : 0 < S) (pt : 0 < T) (pe : 0 < e) (px : 0 < X)
    (pp : 0 < p) (pw : 0 < w) (sw : w ≤ 1) (pj : 0 < j) (pl : 0 < l)
    (len : p * e ^ 2 = l) (sh : H ≤ w) (sm : μ ≤ w * e)
    (sd : d / 8 + w * e / 2 ≤ 5 * e) (cap : C / d ≤ 4 * p * e)
      (sc : C ≤ l * 100) (cube : (T * e) ^ 3 ≤ w * e)
    (cl : lines ≤ ENNReal.ofReal (B * X)) (cs : size ≤ ENNReal.ofReal (S * (X / e)))
    (cp : joint ≤ ENNReal.ofReal (w * p * X)) (ca : approx ≤ ENNReal.ofReal (w * p * X))
    (cj : jump ≤ ENNReal.ofReal (j * w * p * X)) :
    spanCost C d (w * e) μ H (T * e) w p size 0 jump lines joint approx ≤ ENNReal.ofReal
      (((4 * S + 5 * j + 4 * 18 * B + 12 * T + 5 * S / (4 * l)) * w +
        4 * (l * 100) * T * 18 * B) * (p * e * X)) := by
  have h : 1 + 4 * H ≤ 5 := by linarith
  have h' : 1 + H ≤ 2 := by linarith
  have tilt : 2 * (w * e) + 2 * (T * e) ^ 3 ≤ 4 * w * e := by linarith
  have ratio : (4 * H + w) / 4 ≤ 5 * w / 4 := by linarith
  unfold spanCost
  simp only [mul_zero, add_zero]
  let diff := ENNReal.ofReal (18 * p) * ENNReal.ofReal (B * X)
  have dl := mul_le_mul_right cl (ENNReal.ofReal (18 * p))
  apply le_trans (b := ENNReal.ofReal (4 * p * e) *
    (ENNReal.ofReal (w * e) * ENNReal.ofReal (S * (X / e))) +
    (ENNReal.ofReal (5 * e) * ENNReal.ofReal (j * w * p * X) +
      (ENNReal.ofReal (4 * w * e) * diff + ENNReal.ofReal (T * e) *
        (2 * ENNReal.ofReal 5 * ENNReal.ofReal (w * p * X) +
          ENNReal.ofReal 2 * ENNReal.ofReal (w * p * X))) +
      (ENNReal.ofReal (5 * w / 4) * ENNReal.ofReal (S * (X / e)) +
       ENNReal.ofReal (4 * (l * 100) * (T * e)) * diff)))
  · unfold diff
    gcongr
  unfold diff
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  rw [← len]
  exact le_of_eq (by field_simp; ring)

theorem comparison_error {B S T M u e X p w δ Z D σ b H C μ d l : ℝ}
    {area flux lines size joint approx : ℝ≥0∞}
    (pb : 0 < B) (ps : 0 < S) (pt : 0 < T) (pm : 0 < M) (pu : 0 < u)
    (pe : 0 < e) (px : 0 < X) (pp : 0 < p) (pw : 0 < w) (pd : 0 < δ)
    (nz : 0 ≤ Z) (nd : 0 < D) (nb : 0 ≤ b) (sd : δ ≤ w) (sk : 2 * (T * e) ≤ w)
    (sz : Z ≤ w * X) (ss : 4 * σ / (u * D) ^ 2 ≤ S * (X / e)) (sb : b ≤ w * p)
    (nh : 0 ≤ H) (sh : H ≤ w) (sw : w ≤ 1) (pl : 0 < l) (len : p * e ^ 2 = l)
    (sm : μ ≤ w * e) (cut : d / 8 + w * e / 2 ≤ 5 * e) (cap : C / d ≤ 4 * p * e)
    (sc : C ≤ l * 100) (cube : (T * e) ^ 3 ≤ w * e)
    (ca : area ≤ ENNReal.ofReal (w * p * X)) (cl : lines ≤ ENNReal.ofReal (B * X))
    (cf : flux ≤ ENNReal.ofReal (B * X)) (cs : size ≤ ENNReal.ofReal (S * (X / e)))
    (cp : joint ≤ ENNReal.ofReal (w * p * X)) (cg : approx ≤ ENNReal.ofReal (w * p * X))
    (small : T * S ≤ w * p) :
    comparisonCost C d (w * e) μ H (T * e) w p Z δ (M * D) (u * D) σ b w
      size lines joint approx area flux 0 0 ≤
      ENNReal.ofReal (remainder M u B T S l w * (p * e * X)) := by
  have pj : 0 < jumpFactor M u B T S := by
    unfold jumpFactor priceFactor maskFactor; positivity
  apply span_error pb ps pt pe px pp pw sw pj pl len sh sm cut cap sc cube cl cs cp cg
  apply jump_error pb ps pt pm pu pe px pp pw pd nz nd nb sd sk sz ss sb nh (sh.trans sw) ca cl cf
  apply (mul_le_mul_right cs _).trans
  rw [← ENNReal.ofReal_mul (by positivity), show T * e * (S * (X / e)) = T * S * X by field_simp]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small px.le)

end SquarePacking.SquareCovering.Sharp
