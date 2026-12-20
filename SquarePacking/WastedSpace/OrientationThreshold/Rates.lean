module

public import SquarePacking.WastedSpace.OrientationThreshold.Prediction
public import SquarePacking.WastedSpace.TwoOrientationBelow.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rates of the predicted phases

The capped rate can be differentiated at the true inclination bound b
even though the trajectories were selected at a larger, fixed cutoff.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open TransverseFlow TwoOrientationBelow

variable {n : ℕ} {a τ b : ℝ} (P : Packing (Fin n) a a)
  {s : TransportDirection → ℝ}

/-- Pull back the physical gradient bound along either choice of section. -/
theorem transverse_of_gradient (ha : 0 ≤ a) (ht : 0 ≤ τ)
    (d : TransportDirection)
    (iq : Integrable (fun z => ‖fderiv ℝ (gridPhaseSpeed P.pinwheelCompletion τ) z‖)) :
    (∫⁻ p, ENNReal.ofReal |transverseDerivative (gridPhaseRate d P.pinwheelCompletion τ) p|) ≤
      ENNReal.ofReal (∫ z, ‖fderiv ℝ (gridPhaseSpeed P.pinwheelCompletion τ) z‖) := by
  let tile := P.pinwheelCompletion
  let q := gridPhaseSpeed tile τ
  have hd := P.pinwheelCompletion_disjoint ha ha
  have cq : ContDiff ℝ 1 q := (contDiff_gridPhaseSpeed tile hd ht).of_le (by simp)
  have cmp : (∫⁻ p, ENNReal.ofReal |transverseDerivative (gridPhaseRate d tile τ) p|) ≤
      ENNReal.ofReal (∫ z, ‖fderiv ℝ q z‖) := by
    have bound (p : Point) : |transverseDerivative (gridPhaseRate d tile τ) p| ≤
        ‖fderiv ℝ q (d.physical p)‖ := by
      have r := (fderiv ℝ (gridPhaseRate d tile τ) p).le_opNorm ((1, 0) : Point)
      rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at r
      have op : fderiv ℝ (gridPhaseRate d tile τ) p = -fderiv ℝ (q ∘ d.physical) p :=
        ((cq.differentiable_one.comp d.physical.toContinuousLinearEquiv.differentiable
          p).hasFDerivAt.neg).fderiv
      exact r.trans_eq (by rw [op, norm_neg, d.norm_fderiv_physical cq.differentiable_one])
    apply (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (bound p))).trans
    rw [d.lintegral_physical (fun p => ENNReal.ofReal ‖fderiv ℝ q p‖),
      ← ofReal_integral_eq_lintegral_ofReal iq (ae_of_all _ fun _ => norm_nonneg _)]
  exact cmp

theorem transverse_rate :
    ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∀ {n : ℕ} {a b τ : ℝ} (P : Packing (Fin n) a a),
      0 ≤ a → 0 < b → b ≤ δ → b ≤ τ → (∀ i, (P.tile i).inclination ≤ b) →
      ∀ (d : TransportDirection),
      (∫⁻ p, ENNReal.ofReal |transverseDerivative (gridPhaseRate d P.pinwheelCompletion τ) p|) ≤
        ENNReal.ofReal (B*b*P.waste) := by
  obtain ⟨B,η,hB,hη,grad⟩ := exists_gridPhaseSpeed_gradient_bound
  refine ⟨2*B, by positivity, min 1 (Real.sqrt η),
    lt_min one_pos (Real.sqrt_pos_of_pos hη),?_⟩
  intro n a b τ P ha hb small le cap d
  let tile := P.pinwheelCompletion
  let q := gridPhaseSpeed tile τ
  have ht := hb.le.trans le
  have sq : b^2 ≤ η := by
    simpa [Real.sq_sqrt hη.le] using
      pow_le_pow_left₀ hb.le (small.trans (min_le_right ..)) 2
  have same : gridPhaseSpeed tile b = q := by
    unfold q gridPhaseSpeed
    congr 1
    funext i
    have hi : (tile i).inclination ≤ b := by
      cases i with
      | inl j => exact cap j
      | inr z => exact (gridSquare_inclination (z.1.gridIndex z.2)).le.trans hb.le
    rw [cappedSecant,cappedSecant,min_eq_left hi,min_eq_left (hi.trans le)]
  obtain ⟨iq,gradq⟩ := grad ha (sq_nonneg _) sq P
  rw [Real.sqrt_sq hb.le,same] at iq gradq
  have cmp := transverse_of_gradient P ha ht d iq
  apply cmp.trans
  apply ENNReal.ofReal_le_ofReal
  apply gradq.trans
  have he := P.waste_nonneg ha ha
  have one := small.trans (min_le_left ..)
  linarith only [mul_le_mul_of_nonneg_left (nonSlitWaste_le_waste P ha (b^2))
    (mul_nonneg hB.le hb.le),mul_le_mul_of_nonneg_left
      (show b^2 ≤ b by nlinarith) (mul_nonneg hB.le he)]

variable (F : (d : TransportDirection) →
  TransverseFlow (d.velocity P.pinwheelCompletion (2 * τ)) (s d))

theorem rate_mass (ha : 0 ≤ a) (ht : 0 ≤ τ) :
    (∫⁻ p, ENNReal.ofReal (gridPhaseSpeed P.pinwheelCompletion τ p)) ≤
        ENNReal.ofReal P.angularEnergy := by
  obtain ⟨kq,bd⟩ := gridPhaseSpeed_mass_le P ha ht
  have hd := P.pinwheelCompletion_disjoint ha ha
  have cq := (contDiff_gridPhaseSpeed _ hd ht).continuous
  rw [← ofReal_integral_eq_lintegral_ofReal (cq.integrable_of_hasCompactSupport kq)
    (ae_of_all _ fun p => (gridPhaseSpeed_mem _ hd ht p).1)]
  exact ENNReal.ofReal_le_ofReal bd

theorem lift_bound (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    (d : TransportDirection) (p v : Point) (hv : Axis v) :
    let tile := P.pinwheelCompletion
    let g := (F d).predictedLift (gridPhaseRate d tile τ)
    |fderiv ℝ (gridPhysicalLift tile τ F d) p v| ≤
      gridPhaseSpeed tile τ p + |transverseDerivative g (d.physical.symm p)| := by
  intro tile g
  have hd := P.pinwheelCompletion_disjoint ha ha
  have nn := (gridPhaseSpeed_mem tile hd ht.le p).1
  rw [gridPhysicalLift_directional _ hd ht.le]
  have dir : Axis (d.physical.symm v) := by
    rcases hv with rfl|rfl <;> cases d <;> first | left; rfl | right; rfl
  rcases dir with h|h
  · rw [h]; exact le_add_of_nonneg_left nn
  rw [h]
  have cv : ContDiff ℝ 1 (d.velocity tile (2*τ)) :=
    (d.contDiff_velocity tile hd _).of_le (by simp)
  have cr : ContDiff ℝ 1 (gridPhaseRate d tile τ) :=
    (contDiff_gridPhaseRate d tile hd ht.le).of_le (by simp)
  have eq := ((F d).predictedLift_partials cv cr (d.physical.symm p)).2
  rw [gridPhaseRate,d.physical.apply_symm_apply] at eq
  have vel : |d.velocity tile (2*τ) (d.physical.symm p)| ≤ 1 :=
    (d.norm_velocity_le tile (by positivity : 0 < 2*τ) _).trans (by linarith)
  rw [eq_sub_of_add_eq eq]
  apply (abs_sub ..).trans
  rw [abs_neg,abs_of_nonneg nn,abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) vel)

theorem interaction (ha : 0 ≤ a) (ht : 0 < τ) (small : τ ≤ 1 / 16)
    {X Y : Point → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (x : Controls (F .vertical) X A) (y : Controls (F .horizontal) Y B) :
    (∫⁻ p : Point, ENNReal.ofReal (X p) * ENNReal.ofReal (Y p.swap)) ≤
      ENNReal.ofReal (A * B) := by
  let f := transportSlope P.pinwheelCompletion (2*τ)
  have cf : ContDiff ℝ 1 f :=
    (contDiff_transportSlope _ (P.pinwheelCompletion_disjoint ha ha) _).of_le (by simp)
  have vel (p) : ‖f p‖ ≤ 1 / 2 :=
    (abs_smoothSaturation_le (show 0 < 2*τ by positivity) _).trans (by linarith)
  have aux {v w : Point → ℝ} (e : v = fun p => -f p) (e' : w = fun p => f p.swap)
      {t u : ℝ} (V : TransverseFlow v t) (H : TransverseFlow w u)
      (c : Controls V X A) (r : Controls H Y B) :
      (∫⁻ p : Point, ENNReal.ofReal (X p) * ENNReal.ofReal (Y p.swap)) ≤
        ENNReal.ofReal (A * B) := by
    subst v; subst w
    exact c.product r hA cf vel
  exact aux (funext (fun _ => TransportDirection.vertical_velocity ..))
    (funext (fun _ => TransportDirection.horizontal_velocity ..)) _ _ x y

end SquarePacking.WastedSpace.OrientationThreshold
