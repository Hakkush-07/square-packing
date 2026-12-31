module

public import SquarePacking.SquareCovering.Sharp.LocalRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import all SquarePacking.WastedSpace.SharpWaste.SineError

/-! # A linear error estimate for the signed component on the common angular branch -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem boxError_nonneg (t : Fin n → UnitSquare) (L : ℝ) (hk : 0 ≤ K) (z : Point) (R : ℝ) :
    0 ≤ boxError t L K z R :=
  (integral_nonneg (cost_nonneg t L hk)).trans (boxError_bounds t L z hk le_rfl).1

theorem angle_model (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (he' : e ≤ 1) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (hi : z ∈ (complete t L i).closedTile) (small : (complete t L i).inclination ≤ Real.pi / 16)
    (low : boxError t L K z (1000 / e) ≤ Real.pi / 96)
    (hb : |(modelFrame t L z 10 e).angle| ≤ δ) :
    let f := average t L (signedCap δ)
    let β := (modelFrame t L z 10 e).angle
    e * (∫ p in box z (2 * (1 / e)), |Real.sin (f p) - Real.sin β|) ≤
      803 * boxError t L K z (1000 / e) := by
  intro f β
  let w := boxCost t L K
  let W := boxError t L K z (1000 / e)
  let r := 20 * 10 / e
  let s := 2 * (1 / e)
  have rp : 0 < r := by unfold r; positivity
  have sub : s + 2 ≤ r := by unfold s r; field_simp; linarith
  have sr : s ≤ r := by linarith
  have nw := cost_nonneg t L hk
  have iw := integrableOn_box (cost_continuous t L K) z r
  have sw : (∫ p in box z r, w p) ≤ W :=
    (boxError_bounds t L z hk (div_le_div_of_nonneg_right (by norm_num) he.le)).1
  have cf := reference_smooth t L
  have v : boxVariation z r (reference t L) ≤ 2 * ∫ p in box z r, w p :=
    boxVariation_le cf iw fun p _ => (angle_fields c hl h p).2.1
  have mean := (box_poincare z rp cf).1.trans (mul_le_mul_of_nonneg_left v (by positivity))
  let err (p) := |reference t L p - β|
  have ie := integrableOn_box (cf.continuous.sub (continuous_const (y := β))).abs z r
  have cg : Continuous f := (average_regular t L (abs_signedCap_le hp.le)).continuous
  have cmp : (∫ p in box z s, |Real.sin (f p) - Real.sin β|) ≤
      ∫ p in box z s, 3 * w p + err p := by
    apply setIntegral_mono_on (integrableOn_box (by fun_prop) z s)
      (IntegrableOn.mono_set ((iw.const_mul (3 : ℝ)).add ie) (box_mono z sr))
      (measurableSet_box z s)
    intro p hit
    obtain ⟨j, hj, _⟩ := c.label hl p
    have near := common_branch c hl hk h (by unfold s; positivity) sub (sw.trans low)
      hi small j ⟨p, hit, hj⟩
    have orig := (angle_fields c hl h p).2.2 j hj
    have step : |f p - signedCap δ (complete t L j)| ≤ 2 * w p := by
      apply (Complex.abs_re_le_norm (vector t L δ p - capVector δ (complete t L j))).trans
      apply (vector_error c hl h hp hs (incident_near hj)).trans
      unfold w boxCost
      linarith only [mul_nonneg variation_nonneg (h.nonneg p)]
    apply (Real.abs_sin_sub_sin_le ..).trans
    apply (abs_sub_le _ (signedCap δ (complete t L j)) _).trans
    have a := (clip_shrinks _ near hb).trans (abs_sub_le _ (reference t L p) _)
    have b := orig.2 near
    rw [abs_sub_comm] at b
    change _ ≤ 3 * w p + |reference t L p - β|
    change _ ≤ w p at b
    linarith only [step, a, b]
  have lift := setIntegral_mono_set ((iw.const_mul (3 : ℝ)).add ie)
    (ae_of_all _ fun p => add_nonneg (mul_nonneg (by norm_num) (nw p)) (abs_nonneg _))
    (Filter.Eventually.of_forall (box_mono z sr))
  apply (mul_le_mul_of_nonneg_left (cmp.trans lift) he.le).trans
  rw [integral_add' (iw.const_mul _) ie, integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left sw (show (0 : ℝ) ≤ 803 by norm_num))
  change e * (3 * (∫ p in box z r, w p) + ∫ p in box z r, err p) ≤ _
  change (∫ p in box z r, err p) ≤ 2 * r * (2 * ∫ p in box z r, w p) at mean
  have eq : e * r = 200 := by unfold r; field_simp; norm_num
  linarith only [mul_le_mul_of_nonneg_left mean he.le,
    mul_le_mul_of_nonneg_right he' (integral_nonneg (μ := volume.restrict (box z r)) nw),
    congrArg (fun x => x * ∫ p in box z r, w p) eq]

end SquarePacking.SquareCovering.Sharp
