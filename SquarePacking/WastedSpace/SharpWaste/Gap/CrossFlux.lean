module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transverse flux of a fixed set of exceptional labels
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {v w : Point → ℝ} {s₀ s r b : ℝ} {ι : Type} {tile : ι → UnitSquare}
    {δ : ℝ} {d : TransportDirection} {F : TransverseFlow v s₀} {G : TransverseFlow w s}
    {D : ℝ → ℝ}

/-- Orthogonal coordinates on a single leaf. Its argument is physical
time along F, and its value is the entering label of the crossing leaf of G.
The two flows may be anchored on different sections. -/
def crossingLabel (F : TransverseFlow v s₀) (G : TransverseFlow w s) (b t : ℝ) :=
  G.label (t,F.position t b)

def crossingRate (F : TransverseFlow v s₀) (G : TransverseFlow w s) (b t : ℝ) :=
  (1 + v (F.position t b,t) ^ 2) / G.jacobian (F.position t b) (crossingLabel F G b t)

theorem crossing_derivative (F : TransverseFlow v s₀) (G : TransverseFlow w s)
    (hw : ContDiff ℝ 1 w) (perp : ∀ p, w p.swap = -v p) (b t : ℝ) :
    HasDerivAt (crossingLabel F G b) (crossingRate F G b t) t := by
  have path : HasDerivAt (fun u => (u,F.position u b)) (1,v (F.position t b,t)) t :=
    (hasDerivAt_id' t).prodMk (F.velocity t b)
  have h := (G.hasFDerivAt_label hw ((fun u => (u,F.position u b)) t)).comp_hasDerivAt t path
  change HasDerivAt (crossingLabel F G b)
    ((G.jacobian (F.position t b) (crossingLabel F G b t))⁻¹ *
      (1 + -w (t,F.position t b) * v (F.position t b,t))) t at h
  rw [show w (t,F.position t b) = _ from perp (F.position t b,t),neg_neg,← sq,
    ← div_eq_inv_mul] at h
  exact h

theorem crossing_positive (F : TransverseFlow v s₀) (G : TransverseFlow w s) (b t : ℝ) :
    0 < crossingRate F G b t := div_pos (by positivity) (G.jacobian_pos ..)

theorem crossing_increasing (F : TransverseFlow v s₀) (G : TransverseFlow w s)
    (hw : ContDiff ℝ 1 w) (perp : ∀ p, w p.swap = -v p) (b : ℝ) :
    StrictMono (crossingLabel F G b) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(crossing_derivative F G hw perp b t).deriv]
  exact crossing_positive ..

/-- Pull back a discarded physical section to a fixed set of entering
labels. This estimate works even where the Jacobian is very small. -/
theorem entering_width (budget : EntryBudget tile δ d G r D)
    (hw : ContDiff ℝ 1 w) {t : ℝ} (ht : t ∈ Icc s r) {U : Set ℝ} (mu : MeasurableSet U) :
    volume (G.position t ⁻¹' U) ≤ volume U + ENNReal.ofReal (∫ z, D z) := by
  let V := G.position t ⁻¹' U
  have mv : MeasurableSet V :=
    (G.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable mu
  have eq : (∫⁻ z in V, ENNReal.ofReal (G.jacobian t z)) ≤ volume U := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := G.position t)
      (f' := G.jacobian t) mv (fun z _ => (G.hasDerivAt_position hw t z).hasDerivWithinAt)
      (G.bijective t).injective.injOn (fun _ => 1)
    simp only [abs_of_pos (G.jacobian_pos ..),mul_one,setLIntegral_const,one_mul] at h
    exact h.ge.trans (measure_mono (image_preimage_subset ..))
  rw [ofReal_integral_eq_lintegral_ofReal budget.integrable (ae_of_all _ budget.nonneg)]
  apply le_trans _ (add_le_add eq (setLIntegral_le_lintegral V _))
  rw [← lintegral_add_right _ budget.measurable.ennreal_ofReal]
  rw [← one_mul (volume (G.position t ⁻¹' U)),← setLIntegral_const]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_add (G.jacobian_pos ..).le (budget.nonneg _),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (budget.jac z t ht)).1])

/-- The bound holds on *every* leaf. It pays the distortion of the
crossing family once and requires no pointwise upper bound on its Jacobian. -/
theorem crossing_width (budget : EntryBudget tile δ d G r D)
    (hw : ContDiff ℝ 1 w) (perp : ∀ p, w p.swap = -v p)
    {U A : Set ℝ} (ma : MeasurableSet A) (inside : ∀ t ∈ A, F.position t b ∈ Icc s r)
    (bad : ∀ t ∈ A, crossingLabel F G b t ∈ U) :
    volume A ≤ volume U + ENNReal.ofReal (∫ z, D z) := by
  let J := crossingRate F G b
  let X := crossingLabel F G b
  have cost : (∫⁻ z in X '' A, 1 + ENNReal.ofReal (D z)) ≤
      volume U + ENNReal.ofReal (∫ z, D z) := by
    rw [lintegral_add_right _ budget.measurable.ennreal_ofReal,setLIntegral_const,one_mul,
      ofReal_integral_eq_lintegral_ofReal budget.integrable (ae_of_all _ budget.nonneg)]
    exact add_le_add (measure_mono (image_subset_iff.mpr (fun _ hz => bad _ hz)))
      (setLIntegral_le_lintegral ..)
  apply le_trans _ cost
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := J) ma
    (fun t _ => (crossing_derivative F G hw perp b t).hasDerivWithinAt)
    (crossing_increasing F G hw perp b).injective.injOn]
  rw [← one_mul (volume A),← setLIntegral_const]
  apply setLIntegral_mono' ma
  intro t ht
  have bound : G.jacobian (F.position t b) (X t) ≤ 1 + D (X t) :=
    by linarith [(abs_le.mp (budget.jac (X t) _ (inside t ht))).2]
  have pj : 0 < J t := crossing_positive ..
  rw [abs_of_pos pj,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (budget.nonneg _),
    ← ENNReal.ofReal_mul pj.le]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_left bound pj.le)
  unfold J crossingRate X
  rw [div_mul_cancel₀ _ (G.jacobian_pos ..).ne']
  exact le_add_of_nonneg_right (sq_nonneg _)

end SquarePacking.WastedSpace.SharpWaste.Gap
