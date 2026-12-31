module

public import SquarePacking.SquareCovering.Sharp.Centers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common smallness threshold and the local two-sided phase ratio -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem variation_linear (M W : ℝ) : variationCost M W = variationCost M 1 * W := by
  unfold variationCost momentBound
  ring

theorem product_linear (M W : ℝ) : productCost M W = productCost M 1 * W := by
  rw [productCost, variation_linear M W, productCost]
  unfold momentBound
  ring

theorem profile_linear (M α W : ℝ) : profileCost M α W = profileCost M α 1 * W := by
  rw [profileCost, variation_linear M W, product_linear M W, profileCost]
  ring

structure Tolerance (α τ : ℝ) : Prop where
  low : τ ≤ Real.pi / 96
  variation : ∀ w, 0 ≤ w → w ≤ τ → variationCost 10 w ≤ α * 10 / 2
  product : ∀ w, 0 ≤ w → w ≤ τ → productCost 10 w < (α * 10 / 4) ^ 2

theorem tolerance (ha : 0 < α) : ∃ τ > 0, Tolerance α τ := by
  let a := α * 10 / 2
  let b := (α * 10 / 4) ^ 2
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  refine ⟨min (Real.pi / 96) (min (a / (|variationCost 10 1| + 1))
    (b / (|productCost 10 1| + 1))), by positivity, min_le_left .., ?_, ?_⟩
  · intro w nw lw
    rw [variation_linear]
    apply le_trans (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _)
      (le_add_of_nonneg_right zero_le_one)) nw)
    exact (le_div_iff₀' (by positivity)).mp (lw.trans
      (le_trans (min_le_right ..) (min_le_left ..)))
  · intro w nw lw
    rw [product_linear]
    rcases nw.eq_or_lt with eq | pos
    · rw [← eq, mul_zero]; exact pb
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt
      (lt_add_one _)) pos)
    exact (le_div_iff₀' (by positivity)).mp (lw.trans
      (le_trans (min_le_right ..) (min_le_right ..)))

theorem GoodCenter.model (g : GoodCenter t L K e α τ z) (tol : Tolerance α τ)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (he' : e ≤ 1) (ha : 0 < α) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (room : (T + α) * e ≤ δ / 2) (band : ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e)) :
    let f := modelFrame t L z 10 e
    let W := boxError t L K z (1000 / e)
    ModelEstimates (complete t L) f 10 e W ∧ α * e ≤ |Real.sin f.angle| ∧
      (e * ∫ p in box z (2 * (1 / e)),
        |Real.sin (average t L (signedCap δ) p) - Real.sin f.angle|) ≤ 803 * W := by
  intro f W
  obtain ⟨j, hj, _⟩ := c.label hl z
  have cmp := magnitude_error c hl h hp hs (incident_near hj)
  have pay : 18 * (K * density t L 12 z) ≤ 2 * boxCost t L K z := by
    unfold boxCost
    linarith only [mul_nonneg variation_nonneg (h.nonneg z)]
  obtain ⟨lo, up, _, small⟩ := cap_band ha he hs room (complete t L j) band.1 band.2
    (cmp.trans (pay.trans g.point))
  have step := g.near j hj small
  have freq := (reference_sine_band ha he _ lo up small step).1
  have beta : |f.angle| ≤ δ := by
    have le := (abs_abs_sub_abs_le_abs_sub _ _).trans step
    rw [UnitSquare.abs_signedAngle] at le
    unfold f
    linarith [(abs_le.mp le).1]
  have low := g.low.trans tol.low
  refine ⟨?_, freq, angle_model c hl hk h he he' hp hs hj small low beta⟩
  unfold f W
  rw [← show (100 : ℝ) * 10 = 1000 by norm_num]
  exact local_inputs c hl opt hk h le_rfl he he' (by norm_num; exact low) hj small

def ratioFactor (α : ℝ) := 120 * |profileCost 10 α 1| + 2 * Real.pi * 803

theorem ratioFactor_pos (α : ℝ) : 0 < ratioFactor α := by unfold ratioFactor; positivity

theorem ratio_band (g : GoodCenter t L K e α τ z) (tol : Tolerance α τ)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (he' : e ≤ 1) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (flat : verticalFlat (complete t L) e α z)
    (room : (T + α) * e ≤ δ / 2) (band : ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e))
    {u : ℝ} (hu : |u| ≤ 1 / e) :
    let H := horizontalCharacter (complete t L)
    let v := Real.sin ∘ average t L (signedCap δ)
    e ^ 2 * (∫ p in box z (2 * (1 / e)), shiftResidual H u v p) ≤
      ratioFactor α * boxError t L K z (1000 / e) := by
  intro H v
  let W := boxError t L K z (1000 / e)
  have nw : 0 ≤ W := boxError_nonneg t L hk _ _
  obtain ⟨m, freq, err⟩ := g.model tol c hl opt hk h he he' ha hp hs room band
  obtain ⟨b, flat⟩ := flat
  obtain ⟨a, _, area⟩ := m.column le_rfl he ha ha' (tol.variation _ nw g.low) freq b
    (by rw [show (10 : ℝ) * 10 = 100 by norm_num]; exact flat)
  have cv : Continuous v :=
    Real.continuous_sin.comp (average_regular t L (abs_signedCap_le hp.le)).continuous
  apply (local_ratio_bound _ a cv he hu area err).trans
  rw [profile_linear]
  unfold ratioFactor
  change 2 * (6 * 10 * (profileCost 10 α 1 * W)) + 2 * Real.pi * (803 * W) ≤ _ * W
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (profileCost 10 α 1)) nw]

end SquarePacking.SquareCovering.Sharp
