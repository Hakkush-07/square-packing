module

public import SquarePacking.WastedSpace.OrientationThreshold.Envelope
public import SquarePacking.WastedSpace.GridThreshold.PhaseDerivatives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous phase prediction at a variable slit width

For velocity cutoff 2√ε, prediction costs O(E + Y/√ε) in label mass,
where Y is the waste outside the slits. Fixing ε gives the earlier
O(E) error and O(E+A) bound on the deviation from one.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open TransverseFlow

def mismatch {n : ℕ} {a τ s : ℝ} (P : Packing (Fin n) a a) (d : TransportDirection)
    (F : TransverseFlow (d.velocity P.pinwheelCompletion (2 * τ)) s) (p : Point) : ℝ :=
  (rect a a).indicator (fun z => ‖d.phase P.pinwheelCompletion z -
    gridPhase (F.predictedLift (gridPhaseRate d P.pinwheelCompletion τ) z)‖) p

private theorem phase_budget {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)
    (g : Point → ℝ) (p : Point) :
    ENNReal.ofReal ‖gridPhase (F.predictedLift g p) - 1‖ ≤
      8 * ∫⁻ t, ENNReal.ofReal |g (F.position t (F.label p), t)| := by
  have b := norm_gridPhase_sub_le (F.predictedLift g p) 0
  rw [gridPhase_zero,sub_zero] at b
  apply le_trans (ENNReal.ofReal_le_ofReal (b.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8) (abs_nonneg _))))
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  unfold predictedLift rateIntegral
  rw [← Real.norm_eq_abs,intervalIntegral.norm_integral_eq_norm_integral_uIoc,ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  simpa only [Real.eNorm_eq_ofReal_abs] using
    setLIntegral_le_lintegral (μ := volume) (uIoc s p.2)
      (fun t => ENNReal.ofReal |g (F.position t (F.label p),t)|)

/-- Predict at the slit scale. Only the uncovered area outside the slits
carries the inverse square root loss. -/
theorem slit_prediction :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ δ →
      ∀ (P : Packing (Fin n) a a) (d : TransportDirection),
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      let T := P.waste + AboveInt.nonSlitWaste P ε / τ
      ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s),
        d.ExteriorSection tile s ∧
        Controls F (mismatch P d F) (C * T) ∧
        Controls F (fun z => ‖gridPhase (F.predictedLift (gridPhaseRate d tile τ) z) - 1‖)
          (C * (T + P.angularEnergy)) := by
  obtain ⟨A, η, hA, hη, flows⟩ := exists_gridPhase_surviving_labels
  obtain ⟨B, hB, estimate⟩ := exists_prediction_density
  obtain ⟨J, hJ, distortion⟩ := exists_gridVelocity_variation
  obtain ⟨H, hH, disp⟩ := exists_flow_displacement_bound.{0}
  let d₀ := (diskArea 10).toReal
  let U := A + 2*H
  let C := 2*(U+J) + 32*(B*d₀+2) + 32
  have hd₀ : 0 ≤ d₀ := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨C,by unfold C; positivity,min η (1/256),lt_min hη (by norm_num),?_⟩
  intro n a ε ha he tiny P d tile τ T
  obtain ⟨hη',hes⟩ := le_min_iff.mp tiny
  obtain ⟨s,F,G,hs,mG,subG,incoming,loss,good⟩ := flows ha he hη' P d
  refine ⟨s,F,⟨hs,incoming⟩,?_⟩
  let q := gridPhaseRate d tile τ
  let b := d.velocity tile (2 * τ)
  let D (p : Point) := ENNReal.ofReal B * d.wasteDensity tile p +
    2 * gapIndicator tile (d.physical p)
  let E := P.waste
  let pad := H * E
  let bad := Gᶜ ∪ (Icc (-pad) 0 ∪ Icc a (a + pad))
  have ht : 0 ≤ τ := Real.sqrt_nonneg ε
  have hE : 0 ≤ E := P.waste_nonneg ha ha
  have hY : 0 ≤ AboveInt.nonSlitWaste P ε / τ := div_nonneg ENNReal.toReal_nonneg ht
  have hT : 0 ≤ T := add_nonneg hE hY
  have le : E ≤ T := le_add_of_nonneg_right hY
  have hpad : 0 ≤ pad := mul_nonneg hH.le hE
  have hd := P.pinwheelCompletion_disjoint ha ha
  have hb : ContDiff ℝ 1 b := (d.contDiff_velocity tile hd _).of_le (by simp)
  have hw := P.volume_pinwheelCompletion_uncovered ha
  have hf := hw ▸ ENNReal.ofReal_ne_top (r := E)
  have mD : Measurable D := (measurable_const.mul (d.measurable_wasteDensity tile)).add
    (measurable_const.mul ((measurable_gapIndicator tile).comp d.physical.continuous.measurable))
  have mBad : MeasurableSet bad := mG.compl.union (measurableSet_Icc.union measurableSet_Icc)
  have mass : (∫⁻ p, D p) = ENNReal.ofReal ((B * d₀ + 2) * E) := by
    have gap : ∫⁻ p, gapIndicator tile p = ENNReal.ofReal E := by
      rw [gapIndicator, lintegral_indicator
        (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl]
      simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using hw
    dsimp only [D]
    have mw : Measurable (fun p => ENNReal.ofReal B * d.wasteDensity tile p) :=
      measurable_const.mul (d.measurable_wasteDensity tile)
    rw [lintegral_add_left mw,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num),
      d.lintegral_physical (gapIndicator tile), d.lintegral_wasteDensity, hw, gap]
    rw [← ENNReal.ofReal_toReal (diskArea_ne_top 10), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [d₀, E]; ring
  have exc : volume bad ≤ ENNReal.ofReal (U * T) := by
    have sides : volume (Icc (-pad) 0 ∪ Icc a (a + pad)) ≤ ENNReal.ofReal (2 * pad) := by
      apply (measure_union_le ..).trans
      rw [Real.volume_Icc, Real.volume_Icc, zero_sub, neg_neg, add_sub_cancel_left,
        ← ENNReal.ofReal_add hpad hpad, two_mul]
    apply (measure_union_le ..).trans ((add_le_add loss sides).trans _)
    rw [← ENNReal.ofReal_add (mul_nonneg hA.le hT) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change A*T + 2*pad ≤ _
    unfold U pad
    linarith only [mul_le_mul_of_nonneg_left le hH.le]
  have jac : ∀ l ∉ bad, ∀ t, 1 / 2 ≤ F.jacobian t l ∧ F.jacobian t l ≤ 2 :=
    fun l h t => (good l (not_not.mp (not_or.mp h).1) t).1
  have var := distortion ha P d (2*τ)
  have a0 : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nn : 0 ≤ B*d₀+2 := by positivity
  constructor
  · have cap (p) : mismatch P d F p ≤ 2 := by
      unfold mismatch indicator
      split
      · apply (norm_sub_le ..).trans
        simp only [TransportDirection.phase, norm_gridPhase]; norm_num
      · norm_num
    refine (controls_of_paths F hb mBad exc (by positivity) (mul_nonneg hJ.le hE)
      (show 0 ≤ (B*d₀+2)*E by positivity) var mD mass.le cap jac ?_).weaken
        (fun _ => le_rfl) ?_
    · intro p out
      let l := F.label p
      have hl : l ∈ G := not_not.mp (not_or.mp out).1
      have hpos : F.position p.2 l = p.1 := F.position_label p
      by_cases mem : p ∈ rect a a
      · have move := disp _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
          P.pinwheelCompletion_tilted hf d _ s F l s p.2
        rw [F.initial,hpos,hw,ENNReal.toReal_ofReal hE] at move
        have inl : l ∈ Icc 0 a := by
          by_contra h
          apply out
          right
          rcases not_and_or.mp h with lo | hi
          · exact Or.inl ⟨by dsimp [pad];linarith [(abs_le.mp move).2,mem.1.1], le_of_not_ge lo⟩
          · exact Or.inr ⟨le_of_not_ge hi,by dsimp [pad];linarith [(abs_le.mp move).1,mem.1.2]⟩
        have err := estimate tile hd d he hes F (subG hl)
          (fun t => (good l hl t).2) p.2 (by linarith [mem.2.1])
        have width : d.width a a = a := by cases d <;> rfl
        have start := F.incoming_pinwheel_phase P ha ha d (subG hl) (by linarith : s ≤ 0)
          (by rw [F.initial,width];exact inl)
        rw [start,one_mul] at err
        have here : F.sectionPath l p.2 = p := by simp [sectionPath,hpos]
        rw [here] at err
        rw [mismatch,indicator_of_mem mem,ofReal_norm]
        have π8 : ENNReal.ofReal (2*Real.pi) ≤ 8 := by
          rw [← ENNReal.ofReal_ofNat (n := 8)]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])
        exact err.trans (mul_le_mul π8 (setLIntegral_le_lintegral _ _) bot_le bot_le)
      · rw [mismatch,indicator_of_notMem mem,ENNReal.ofReal_zero]
        exact bot_le
    · change 2*(U*T+J*E)+32*((B*d₀+2)*E) ≤ C*T
      unfold C
      linarith only [mul_le_mul_of_nonneg_left le hJ.le,mul_le_mul_of_nonneg_left le nn,hT]
  · obtain ⟨kq,bd⟩ := gridPhaseSpeed_mass_le P ha ht
    have cq := (contDiff_gridPhaseSpeed tile hd ht).continuous
    have pos (p : Point) := (gridPhaseSpeed_mem tile hd ht p).1
    have mrate : (∫⁻ p, ENNReal.ofReal |q p|) ≤ ENNReal.ofReal P.angularEnergy := by
      simp only [q,gridPhaseRate,abs_neg,abs_of_nonneg (pos _)]
      rw [d.lintegral_physical (fun p => ENNReal.ofReal (gridPhaseSpeed tile τ p)),
        ← ofReal_integral_eq_lintegral_ofReal (cq.integrable_of_hasCompactSupport kq)
          (ae_of_all _ pos)]
      exact ENNReal.ofReal_le_ofReal bd
    have mq := (contDiff_gridPhaseRate d tile hd ht).continuous.abs.measurable.ennreal_ofReal
    have cap (p) : ‖gridPhase (F.predictedLift q p) - 1‖ ≤ 2 := by
      apply (norm_sub_le ..).trans; simp; norm_num
    exact (controls_of_paths F hb mBad exc (by positivity) (mul_nonneg hJ.le hE) a0 var mq
      mrate cap jac (fun p _ => phase_budget F q p)).weaken (fun _ => le_rfl) (by
        change 2*(U*T+J*E)+32*P.angularEnergy ≤ C*(T+P.angularEnergy)
        unfold C
        linarith only [hT,mul_le_mul_of_nonneg_left le hJ.le,mul_nonneg hU a0,
          mul_nonneg hJ.le a0,mul_nonneg nn a0,mul_nonneg nn hT])

/-- Fixing the slit scale recovers an error proportional to the total waste. -/
theorem predicted :
    ∃ τ > (0:ℝ), τ ≤ 1 / 16 ∧ ∃ C > (0:ℝ), ∀ {n : ℕ} {a : ℝ}, 0 ≤ a →
      ∀ (P : Packing (Fin n) a a) (d : TransportDirection),
      let tile := P.pinwheelCompletion
      ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s),
        d.ExteriorSection tile s ∧
        Controls F (mismatch P d F) (C * P.waste) ∧
        Controls F (fun z => ‖gridPhase (F.predictedLift (gridPhaseRate d tile τ) z) - 1‖)
          (C * (P.waste + P.angularEnergy)) := by
  obtain ⟨C,hC,δ,hδ,pred⟩ := slit_prediction
  let ε := min δ (1/256)
  have he : 0 < ε := lt_min hδ (by norm_num)
  have hes : ε ≤ 1 / 256 := min_le_right ..
  let τ := Real.sqrt ε
  have ht : 0 < τ := Real.sqrt_pos_of_pos he
  have small : τ ≤ 1 / 16 := by nlinarith [show τ^2 = ε from Real.sq_sqrt he.le]
  refine ⟨τ,ht,small,C*(1+1/τ),by positivity,?_⟩
  intro n a ha P d tile
  obtain ⟨s,F,ext,x,y⟩ := pred ha he (min_le_left ..) P d
  have le := div_le_div_of_nonneg_right (nonSlitWaste_le_waste P ha ε) ht.le
  have mass : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨s,F,ext,x.weaken (fun _ => le_rfl) ?_,y.weaken (fun _ => le_rfl) ?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    simp only [div_eq_mul_inv] at le ⊢
    linarith only [le]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have am := div_nonneg mass ht.le
    simp only [div_eq_mul_inv] at le am ⊢
    linarith only [le,am]

end SquarePacking.WastedSpace.OrientationThreshold
