module

public import SquarePacking.WastedSpace.TiltScales.Gate
public import SquarePacking.WastedSpace.TiltScales.Path
public import SquarePacking.WastedSpace.OrientationThreshold.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localizing the two predicted phases

The transverse derivative in one direction is paired with a weighted
deviation in the other. The cutoff remains on the undifferentiated
factor in each of the two products.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TiltScales

open Fourier TwoOrientationBelow OrientationThreshold TransverseFlow

variable {n : ℕ} {L b τ : ℝ} {χ : Point → ℝ}
    (P : Packing (Fin n) L L) {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) →
      TransverseFlow (d.velocity P.pinwheelCompletion (2 * τ)) (s d))

private theorem test_gradient {f : Point → ℂ} (cf : ContDiff ℝ 1 f) (bd : ∀ p, ‖f p‖ ≤ 1)
    (cc : ContDiff ℝ 1 χ) (nn : ∀ p, 0 ≤ χ p) {G R : ℝ} (hg : 0 ≤ G) (hr : 0 ≤ R)
    (grad : (∫⁻ p, ‖fderiv ℝ χ p‖ₑ) ≤ ENNReal.ofReal G) (v) (hv : Axis v)
    (est : (∫⁻ p, ENNReal.ofReal (χ p * ‖directional v f p‖)) ≤ ENNReal.ofReal R) :
    (∫⁻ p, ‖directional v (fun z => (χ z : ℂ) * f z) p‖ₑ) ≤ ENNReal.ofReal (G+R) := by
  have c : ContDiff ℝ 1 (fun p => (χ p : ℂ)) := Complex.ofRealCLM.contDiff.comp cc
  rw [ENNReal.ofReal_add hg hr]
  apply le_trans _ (add_le_add grad est)
  rw [← lintegral_add_left (cc.continuous_fderiv one_ne_zero).measurable.eNorm]
  refine lintegral_mono fun p => ?_
  have eq : directional v (fun q => (χ q : ℂ)) p = (fderiv ℝ χ p v : ℂ) :=
    congrArg (fun D : Point →L[ℝ] ℂ => D v)
      ((Complex.ofRealCLM.hasFDerivAt.comp p (cc.differentiable_one p).hasFDerivAt).fderiv)
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _)
    (mul_nonneg (nn _) (norm_nonneg _)),directional_mul v p c.differentiable_one
      cf.differentiable_one,eq]
  apply ENNReal.ofReal_le_ofReal
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs (χ _),
    abs_of_nonneg (nn p)]
  apply add_le_add_left
  apply (mul_le_of_le_one_right (norm_nonneg _) (bd _)).trans
  simpa only [show ‖v‖ = 1 by rcases hv with rfl|rfl <;> simp,mul_one] using
    (fderiv ℝ χ p).le_opNorm v

private theorem deviation_control (hl : 0 ≤ L) (ht : 0 < τ) (sm : τ ≤ 1 / 16)
    (cc : ContDiff ℝ 1 χ) (unit : ∀ z, χ z ∈ Icc 0 1)
    {J G Q : ℝ} (hj : 0 ≤ J) (hg : 0 ≤ G) (hq : 0 ≤ Q)
    (grad : (∫⁻ p, ‖fderiv ℝ χ p‖ₑ) ≤ ENNReal.ofReal G)
    (rate : (∫⁻ p, ENNReal.ofReal (χ p * gridPhaseSpeed P.pinwheelCompletion τ p)) ≤
      ENNReal.ofReal Q) (d : TransportDirection)
    (var : (∫⁻ p, ENNReal.ofReal
      |transverseDerivative (d.velocity P.pinwheelCompletion (2 * τ)) p|) ≤ ENNReal.ofReal J) :
    Controls (F d) (weightedDeviation P F χ d) (6*J+32*(G+Q)) := by
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cv : ContDiff ℝ 1 (d.velocity tile (2 * τ)) :=
    (d.contDiff_velocity _ hd _).of_le (by simp)
  apply gated_paths (χ := χ ∘ d.physical) (F d) cv (fun z =>
    (d.norm_velocity_le tile (by positivity : 0 < 2 * τ) z).trans (by linarith))
    (contDiff_gridPhaseRate d tile hd ht.le).continuous
    (cc.comp d.physical.toContinuousLinearEquiv.contDiff)
    (fun z => unit (d.physical z)) hj hg hq var
  · have eq (z) : ‖fderiv ℝ (χ ∘ d.physical) z‖ₑ = ‖fderiv ℝ χ (d.physical z)‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm,d.norm_fderiv_physical cc.differentiable_one]
    simp_rw [eq]
    rwa [d.lintegral_physical (fun z => ‖fderiv ℝ χ z‖ₑ)]
  · simp only [Function.comp_apply,gridPhaseRate,abs_neg,
      abs_of_nonneg (gridPhaseSpeed_mem tile hd ht.le _).1]
    rwa [d.lintegral_physical (fun p => ENNReal.ofReal (χ p * gridPhaseSpeed tile τ p))]

private theorem test_difference (hl : 0 ≤ L) {p : Point} {i : Fin n}
    (mem : p ∈ (P.tile i).openTile) (hb : 0 < b) (sm : b ≤ 1 / 16)
    (cap : (P.tile i).inclination ≤ b) (unit : χ p ∈ Icc 0 1)
    {w e : ℝ} (near : |χ p - w| ≤ e) :
    ‖(χ p : ℂ) * field P F p - w • target (P.tile i)‖ ≤
      32*b + (e + χ p * error P F p) := by
  let t := target (P.tile i)
  have bd : ‖t‖ ≤ 1 := by
    unfold t target
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (act_le (norm_gridPhase _)).1).trans
      (act_le (norm_gridPhase _)).1
  rw [Complex.real_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((χ p : ℂ) * t) _).trans
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg unit.1]
  linarith only [mul_le_mul_of_nonneg_left (field_error P F hl mem hb sm cap) unit.1,
    mul_le_mul_of_nonneg_right unit.2 hb.le,
    (mul_le_of_le_one_right (abs_nonneg (χ p-w)) bd).trans near]

/-- The only contribution of tilts above the cutoff comes through the
two waste terms in M and T. In particular, M contains no discarded energy. -/
theorem localized_test :
    ∃ U > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n : ℕ} {L K r b : ℝ},
      0 ≤ L → 1 ≤ K → 0 < r → r ≤ η → r ≤ b → b ≤ 1 / 16 →
      ∀ (P : Packing (Fin n) L L),
      let w := fun i => gridCutoff K r (P.tile i)
      let T := P.waste + AboveInt.nonSlitWaste P r / Real.sqrt r
      let M := cutoffEnergy P w + (P.waste + AboveInt.nonSlitWaste P r / r)
      ∃ (u : Point → ℂ) (e : Point → ℝ), ContDiff ℝ 1 u ∧ (∀ p, ‖u p‖ ≤ 1) ∧
        (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → u p = 0) ∧
        (∀ v, Axis v → (∫⁻ p, ‖directional v u p‖ₑ) ≤ ENNReal.ofReal (U*(1+b*T)*M)) ∧
        (∀ p, 0 ≤ e p) ∧ (∫⁻ p, ENNReal.ofReal (e p)) ≤ ENNReal.ofReal (U*(1+T)*M) ∧
        ∀ i, (P.tile i).inclination ≤ b → ∀ p ∈ (P.tile i).openTile,
          ‖u p - w i • target (P.tile i)‖ ≤ 32*b + e p := by
  obtain ⟨G,hG,η₀,h₀,gate⟩ := cutoff_gate
  obtain ⟨C,hC,η₁,h₁,pred⟩ := slit_prediction
  obtain ⟨B,η₂,hB,h₂,rate⟩ := exists_gridPhaseSpeed_gradient_bound
  obtain ⟨J,hJ,vel⟩ := exists_gridVelocity_variation
  let V := 6*J + 32*(G+(1+G))
  have hv : 0 < V := by unfold V; positivity
  let U := G + 16*(1+G) + 16*B*V + 2*C*V + C^2
  have hu : 0 < U := by unfold U; positivity
  refine ⟨U,hu,min (min η₀ η₁) (min η₂ (1/256)),by positivity,?_⟩
  intro n L K r b hl hK hr tiny rb small P w T M
  obtain ⟨⟨g₀,g₁⟩,g₂,cap⟩ := le_min_iff.mp tiny |>.imp le_min_iff.mp le_min_iff.mp
  let τ := Real.sqrt r
  have ht : 0 < τ := Real.sqrt_pos_of_pos hr
  have sq : τ^2 = r := Real.sq_sqrt hr.le
  have sm : τ ≤ 1 / 16 := by nlinarith only [cap,sq]
  have hE := P.waste_nonneg hl hl
  have hY : 0 ≤ AboveInt.nonSlitWaste P r := ENNReal.toReal_nonneg
  have hX : 0 ≤ cutoffEnergy P w :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (gridCutoff_mem ..).1 (sq_nonneg _)
  have hm : 0 ≤ M := by unfold M; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hb := hr.trans_le rb
  have em : P.waste ≤ M := by unfold M; linarith only [hX,div_nonneg hY hr.le]
  have xm : cutoffEnergy P w ≤ M := le_add_of_nonneg_right (by positivity)
  have tm : T ≤ M := by
    have le : r ≤ Real.sqrt r := by change r ≤ τ; nlinarith only [sm,sq,ht]
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left hY hr le))
      (le_add_of_nonneg_left hX)
  obtain ⟨χ,e,cc,unit,me,en,mass,grad,near,iq⟩ := gate hl (zero_lt_one.trans_le hK) hr g₀ P
  have gl : G * (P.waste + AboveInt.nonSlitWaste P r / (K*r)) ≤ G*M := by
    apply mul_le_mul_of_nonneg_left _ hG.le
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left hY hr
      (le_mul_of_one_le_left hr.le hK))) (le_add_of_nonneg_left hX)
  have eg := mass.trans (ENNReal.ofReal_le_ofReal gl)
  have q : (∫⁻ p, ENNReal.ofReal (χ p * gridPhaseSpeed P.pinwheelCompletion τ p)) ≤
      ENNReal.ofReal ((1+G)*M) :=
    iq.trans (ENNReal.ofReal_le_ofReal (by linarith only [gl,xm]))
  have grad' : (∫⁻ z, ‖fderiv ℝ χ z‖ₑ) ≤ ENNReal.ofReal (G*M) := by
    simp_rw [← ofReal_norm]
    exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (grad z)).trans eg
  have h := pred hl hr g₁ P
  dsimp only at h
  choose s F ext x _ using h
  have hd := P.pinwheelCompletion_disjoint hl hl
  have y (d) : Controls (F d) (weightedDeviation P F χ d) (V*M) := by
    apply (deviation_control P F hl ht sm cc unit (by positivity : 0 ≤ J*P.waste)
      (by positivity) (by positivity) grad' q d (vel hl P d _)).weaken (fun _ => le_rfl)
    unfold V
    linarith only [mul_le_mul_of_nonneg_left em hJ.le]
  obtain ⟨ir,dr⟩ := rate hl hr.le g₂ P
  have z (d) : Controls (F d) (variation P F d) (B*(b*T)) := by
    apply Controls.transverse (F d) ((d.contDiff_velocity _ hd _).of_le (by simp))
      ((contDiff_gridPhaseRate d _ hd ht.le).of_le (by simp))
    apply (transverse_of_gradient P hl ht.le d ir).trans
    apply ENNReal.ofReal_le_ofReal
    apply dr.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply le_trans _ (mul_le_mul_of_nonneg_right rb hT)
    unfold T
    rw [mul_add,← mul_div_assoc,div_eq_iff ht.ne' |>.mpr
      (show r * AboveInt.nonSlitWaste P r = τ * AboveInt.nonSlitWaste P r * τ by
        rw [← sq];ring)]
  have cf := field_smooth P F hl ht.le
  have cn (p) := (unit p).1
  obtain ⟨c,inc⟩ := field_incoming P F hl ht.le ext
  refine ⟨fun p => (χ p : ℂ) * field P F p,fun p => e p + χ p * error P F p,
    (Complex.ofRealCLM.contDiff.comp cc).mul cf,?_,
    ⟨c,fun p h => by simp only [inc p h,mul_zero]⟩,?_,
    fun p => add_nonneg (en p) (mul_nonneg (cn p) (error_nn ..)),?_,
    fun i hi p hp => test_difference P F hl hp hb small hi (unit p) (near i p hp)⟩
  · intro p
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cn p)]
    exact (mul_le_of_le_one_right (cn p) (field_le ..)).trans (unit p).2
  · intro v axis
    have point := weighted_field_gradient P F hl ht sm (by positivity) (by positivity)
      z cc.continuous cn (by positivity) q y v axis
    apply (test_gradient cf (field_le P F) cc cn (by positivity) (by positivity) grad'
      v axis point).trans
    apply ENNReal.ofReal_le_ofReal
    have l : G + 16*(1+G) ≤ U := by unfold U; linarith [mul_pos hB hv,mul_pos hC hv,sq_nonneg C]
    have m : 16*B*V ≤ U := by unfold U; linarith [mul_pos hC hv,sq_nonneg C]
    linarith only [mul_le_mul_of_nonneg_right l hm,
      mul_le_mul_of_nonneg_right m (show 0 ≤ b*T*M by positivity)]
  · have err := weighted_error_integral P F hl ht sm (A := C*T) (B := V*M)
      (by positivity) (by positivity) x cc.continuous unit y
    simp only [ENNReal.ofReal_add (en _) (mul_nonneg (cn _) (error_nn ..))]
    rw [lintegral_add_left me.ennreal_ofReal]
    apply (add_le_add eg err).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have l : G ≤ U := by unfold U; linarith [mul_pos hB hv,mul_pos hC hv,sq_nonneg C]
    have m : 2*C*V+C^2 ≤ U := by unfold U; linarith [mul_pos hB hv]
    linarith only [mul_le_mul_of_nonneg_right l hm,
      mul_le_mul_of_nonneg_right m (mul_nonneg hT hm),
      mul_le_mul_of_nonneg_left tm (show 0 ≤ C^2*T by positivity)]

end SquarePacking.WastedSpace.TiltScales
