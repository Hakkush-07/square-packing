module

public import SquarePacking.WastedSpace.GridThreshold.AxialPacking
public import SquarePacking.Transport.GridPhase
import SquarePacking.Fourier.DetectorConcentration
import SquarePacking.Transport.RealSectionDefect
import SquarePacking.Transport.JointFlow
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Counting tiles with two displaced grid phases

Follow the two families of characteristics of a fixed smoothed slope. In
each direction the defective phase has an integrable majorant on incoming
labels after multiplication by the section Jacobian. The change of variables
to the pair of incoming labels bounds the area where both phases deviate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace SquarePacking.WastedSpace

theorem phase_separation (t : ℝ) (h : ¬ ∃ j : ℤ, |t - j| ≤ 1 / 10) :
    2 / 5 ≤ ‖gridPhase t - 1‖ := by
  let x := t - round t
  have hx : |x| ≤ 1 / 2 := abs_sub_round t
  have hfar : 1 / 10 < |x| := lt_of_not_ge fun he => h ⟨round t, he⟩
  have heq : gridPhase t = gridPhase x := by
    have h' := gridPhase_add x (round t)
    rw [gridPhase_intCast, mul_one] at h'
    simpa [x] using h'
  rw [heq, gridPhase, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have w : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have lower := Real.mul_abs_le_abs_sin w
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |x|) = 2 * |x| by field_simp] at lower
  norm_num
  linarith

/-- A label outside the two boundary bands enters the board through its incoming
side whenever its trajectory meets the board. -/
private theorem incoming_mem {s pad l x x₀ : ℝ} (hx : x ∈ Icc 0 s)
    (hd : |x - l| ≤ pad) (h₀ : |x₀ - l| ≤ pad)
    (hout : l ∉ Icc (-pad) pad ∪ Icc (s - pad) (s + pad)) : x₀ ∈ Icc 0 s := by
  rw [abs_le] at hd h₀
  constructor
  · by_contra! hneg
    exact hout (Or.inl ⟨by linarith [hx.1], by linarith⟩)
  · by_contra! hgt
    exact hout (Or.inr ⟨by linarith, by linarith [hx.2]⟩)

private theorem phase_budget {a j : ℝ} {W : ℝ≥0∞} (ha : a ≤ 1 / 8) (hj : j ≤ 2)
    (h : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal a + ENNReal.ofReal (2 * Real.pi) * (2 * W)) :
    ENNReal.ofReal j ≤ ENNReal.ofReal (64 * Real.pi) * W := by
  by_cases ht : W = ⊤
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
    exact le_top
  have hb := h.trans (add_le_add (ENNReal.ofReal_le_ofReal ha) le_rfl)
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hb, hj])

private theorem exists_defect_envelope :
    ∃ r C : ℝ, 0 < r ∧ 2 * r ≤ 1 / 2 ∧ 0 < C ∧
      ∀ {n : ℕ} {s : ℝ} (P : Packing (Fin n) s s), 0 ≤ s → ∀ d : TransportDirection,
      ∃ (t₀ : ℝ) (F : TransverseFlow (d.velocity P.pinwheelCompletion r) t₀) (Q : ℝ → ℝ≥0∞),
        Measurable Q ∧ (∫⁻ l, Q l) ≤ ENNReal.ofReal (C * (P.waste + P.angularEnergy)) ∧
        ∀ p ∈ rect s s, 1 / 4 ≤ ‖d.phase P.pinwheelCompletion p - 1‖ →
          ENNReal.ofReal (F.jacobian p.2 (F.label p)) ≤ Q (F.label p) := by
  obtain ⟨K, τ₀, B, hK, hτ₀, hB, hv, hangle, flow⟩ := exists_edgeAvoiding_flow.{0}
  obtain ⟨A, hA, phase⟩ := exists_trajectory_phase_control.{0}
  obtain ⟨L, hL, disp⟩ := exists_flow_displacement_bound.{0}
  obtain ⟨D, hD, deriv⟩ := TransportDirection.exists_fderiv_bound.{0}
  let τ := min τ₀ (min 1 (1 / (8 * A * K)))
  let r := K * τ
  have ht : 0 < τ := lt_min hτ₀ (lt_min zero_lt_one (by positivity))
  have ht₀ : τ ≤ τ₀ := min_le_left ..
  have hr := mul_pos hK ht
  have hv' : 2 * r ≤ 1 / 2 := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht₀ hK.le) (by norm_num)).trans hv
  have herr : A * K * τ ^ 2 ≤ 1 / 8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 8 * A * K)).mp
      (show τ ≤ 1 / (8 * A * K) from (min_le_right ..).trans (min_le_right ..))
    have hτ : τ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
    nlinarith only [b, mul_le_mul_of_nonneg_left
      (show τ ^ 2 ≤ τ by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hτ)]) (mul_pos hA hK).le]
  let C := B.toReal / τ + 4 * L + D * (diskArea 10).toReal + 64 * Real.pi
  refine ⟨r, C, hr, hv', by dsimp [C]; positivity, ?_⟩
  intro n s P hs d
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hs hs
  have hw := P.volume_pinwheelCompletion_uncovered hs
  have hfin := hw ▸ ENNReal.ofReal_ne_top (r := P.waste)
  have hE := P.waste_nonneg hs hs
  have hA₀ : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨t₀, F, H, hbad, _⟩ := flow _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted d τ ht ht₀
  have cb : ContDiff ℝ 1 (d.velocity tile r) := (d.contDiff_velocity tile hd r).of_le (by simp)
  let G := F.survivingLabels d tile τ
  let pad := L * P.waste
  let edges := Icc (-pad) pad ∪ Icc (s - pad) (s + pad)
  let bad := Gᶜ ∪ edges
  let w := d.wasteDensity tile
  let drift := fun z => phaseDriftDensity tile r (d.physical z)
  let Q := fun l : ℝ => bad.indicator (fun _ => (1 : ℝ≥0∞)) l +
    ENNReal.ofReal D * F.weightedCost w l + ENNReal.ofReal (64 * Real.pi) * F.weightedCost drift l
  have bedge : MeasurableSet edges := measurableSet_Icc.union measurableSet_Icc
  have mb : MeasurableSet bad := (F.measurableSet_survivingLabels cb d tile τ).compl.union bedge
  have mw := d.measurable_wasteDensity tile
  have md : Measurable drift :=
    (measurable_phaseDriftDensity tile hd r).comp d.physical.continuous.measurable
  have m₀ : Measurable (bad.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator mb
  have m₁ : Measurable (fun l => ENNReal.ofReal D * F.weightedCost w l) :=
    measurable_const.mul (F.measurable_weightedCost cb mw)
  have m₂ : Measurable (fun l => ENNReal.ofReal (64 * Real.pi) * F.weightedCost drift l) :=
    measurable_const.mul (F.measurable_weightedCost cb md)
  refine ⟨t₀, F, Q, (m₀.add m₁).add m₂, ?_, ?_⟩
  · have hp := mul_nonneg hL.le hE
    have he : volume edges ≤ ENNReal.ofReal (4 * pad) := by
      apply (measure_union_le ..).trans
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hG : volume Gᶜ ≤ ENNReal.ofReal (B.toReal / τ * P.waste) := by
      rw [ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg ht.le),
        ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_toReal hB, ← hw]
      simpa only [tile, G, div_eq_mul_inv, mul_right_comm] using hbad
    have hb := (measure_union_le Gᶜ edges).trans (add_le_add hG he)
    have hdint : (∫⁻ p, drift p) ≤ ENNReal.ofReal (P.waste + P.angularEnergy) := by
      rw [show (∫⁻ p, drift p) = _ from d.lintegral_physical (phaseDriftDensity tile r),
        P.lintegral_phaseDriftDensity_pinwheel hs hs,
        ENNReal.ofReal_add hE hA₀]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (P.smallAngleEnergy_le r))
    dsimp only [Q]
    have m₀₁ : Measurable (fun l => bad.indicator (fun _ => (1 : ℝ≥0∞)) l +
        ENNReal.ofReal D * F.weightedCost w l) := m₀.add m₁
    rw [lintegral_add_left m₀₁, lintegral_add_left m₀, lintegral_indicator mb,
      setLIntegral_const, one_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, F.lintegral_weightedCost cb mw,
      F.lintegral_weightedCost cb md, d.lintegral_wasteDensity, hw]
    apply (add_le_add (add_le_add hb le_rfl) (mul_le_mul_right hdint _)).trans
    rw [← ENNReal.ofReal_toReal (diskArea_ne_top 10)]
    repeat first
      | rw [← ENNReal.ofReal_mul (by positivity)]
      | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [pad, C]
    have hcoef : 0 ≤ B.toReal / τ + 4 * L + D * (diskArea 10).toReal := by positivity
    nlinarith only [mul_nonneg hcoef hA₀]
  · intro p hrect hdef
    let l := F.label p
    have hpos : F.position p.2 l = p.1 := F.position_label p
    by_cases h : l ∈ bad
    · have j := F.jacobian_deviation_le cb p.2 l
      have deriv_le (z : Point) : ENNReal.ofReal |transverseDerivative (d.velocity tile r) z| ≤
          ENNReal.ofReal D * w z := by
        have e := deriv _ tile hd d r z
        have op := (fderiv ℝ (d.velocity tile r) z).le_opNorm (1, 0)
        have hn : ‖((1, 0) : Point)‖ = 1 := by simp
        rw [hn, mul_one, Real.norm_eq_abs] at op
        have hf : w z ≠ ⊤ := localWaste_ne_top _ 10 _
        rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul hD.le]
        exact ENNReal.ofReal_le_ofReal (op.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans e))
      have bound := j.trans (F.weightedCost_le_mul D deriv_le l)
      change _ ≤ Q l
      simp only [Q, indicator_of_mem h]
      apply le_add_right <| le_trans _ (add_le_add (le_refl (1 : ℝ≥0∞)) bound)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (F.jacobian p.2 l - 1)])
    · have good : l ∈ G := not_not.mp (not_or.mp h).1
      have hdsp (t : ℝ) : |F.position t l - l| ≤ pad := by
        have e := disp _ tile hd _ (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted
          hfin d r t₀ F l t₀ t
        rwa [F.initial, hw, ENNReal.toReal_ofReal hE] at e
      have hin := incoming_mem hrect.1 (hpos ▸ hdsp p.2) (hdsp 0) (not_or.mp h).2
      have hcut : r ≤ slopeCutoffAngle := (mul_le_mul_of_nonneg_left ht₀ hK.le).trans
        (hangle.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos]))
      have ph := (phase H hd hK ht hv' hcut good hrect.2.1).1
      have hwidth : d.width s s = s := by cases d <;> rfl
      change ‖d.phase tile (F.position p.2 l, p.2) - d.phase tile (F.position 0 l, 0)‖ₑ ≤ _ at ph
      rw [hpos, d.pinwheel_phase_on_boundary P hs hs (by rwa [hwidth]) (Or.inl rfl),
        gridPhase_zero] at ph
      have hc := F.trajectory_cost_le_two drift (fun t => (H.jacobian_bounds t l good.1).1)
      have hnorm : ENNReal.ofReal (1 / 4) ≤ ‖d.phase tile p - 1‖ₑ := by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hdef
      have hdrift : (∫⁻ t in Ioc 0 p.2, drift (F.position t l, t)) ≤ 2 * F.weightedCost drift l :=
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans hc
      have b := hnorm.trans (ph.trans (add_le_add (min_le_left ..) (mul_le_mul_right hdrift _)))
      exact (phase_budget herr (H.jacobian_bounds _ l good.1).2 b).trans (le_add_left le_rfl)

/-- The number of small tiles with both centre phases displaced is bounded
by a universal constant times the square of waste plus total angular energy.
This applies to every square board. -/
theorem exists_exceptionalTiles_card_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {s t : ℝ} (P : Packing (Fin n) s s), 0 ≤ s → t ≤ 1 / 100 →
      ((exceptionalTiles P t).card : ℝ) ≤ C * (P.waste + P.angularEnergy) ^ 2 := by
  classical
  obtain ⟨r, C, hr, hr', hC, env⟩ := exists_defect_envelope
  refine ⟨C ^ 2, sq_pos_of_pos hC, ?_⟩
  intro n s t P hs ht
  let S := exceptionalTiles P t
  let B := ⋃ i : S, (P.tile i).openTile
  have mb : MeasurableSet B :=
    MeasurableSet.iUnion fun i => (P.tile i).isOpen_openTile.measurableSet
  have ar : volume B = S.card := by
    rw [show volume B = _ from measure_iUnion (fun i j h => P.disjoint (Subtype.coe_injective.ne h))
      (fun i : S => (P.tile i).isOpen_openTile.measurableSet), tsum_fintype]
    simp
  have fail (d : TransportDirection) {z : Point} (hz : z ∈ B) :
      d.physical.symm z ∈ rect s s ∧
      1 / 4 ≤ ‖d.phase P.pinwheelCompletion (d.physical.symm z) - 1‖ := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨hα, far⟩ := (Finset.mem_filter.mp (show i.val ∈ exceptionalTiles P t from i.property)).2
    have hθ : (P.tile i).inclination ≤ 1 / 100 := hα.trans ht
    have hcap : (P.tile i).inclination ≤ slopeCutoffAngle := by
      unfold slopeCutoffAngle; linarith [Real.pi_gt_three]
    have hpos := P.contained i ((P.tile i).openTile_subset_closedTile hi)
    refine ⟨?_, ?_⟩
    · cases d <;> first | exact hpos | exact ⟨hpos.2, hpos.1⟩
    have hcenter : 2 / 5 ≤ ‖d.component (P.centerPhase z) - 1‖ := by
      rw [P.centerPhase_of_mem hi]
      cases d
      · exact phase_separation _ (fun h => far (Or.inr h))
      · exact phase_separation _ (fun h => far (Or.inl h))
    have hgap := d.centerPhase_error_of_completion P (P.realCompletion hs hs) hi hcap
    have htri := norm_sub_le_norm_sub_add_norm_sub (d.component (P.centerPhase z))
      (d.phase P.pinwheelCompletion (d.physical.symm z)) 1
    have he : 2 * Real.pi * (P.tile i).inclination ≤ 8 * (1 / 100 : ℝ) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) hθ (P.tile i).inclination_nonneg (by norm_num)
    change ‖d.component (P.centerPhase z) -
      d.phase P.pinwheelCompletion (d.physical.symm z)‖ ≤ _ at hgap
    linarith
  let f := transportSlope P.pinwheelCompletion r
  have ev := env P hs .vertical
  have eh := env P hs .horizontal
  rw [show TransportDirection.vertical.velocity P.pinwheelCompletion r = fun p => -f p
    from funext (fun _ => TransportDirection.vertical_velocity ..)] at ev
  rw [show TransportDirection.horizontal.velocity P.pinwheelCompletion r = fun p => f p.swap
    from funext (fun _ => TransportDirection.horizontal_velocity ..)] at eh
  obtain ⟨tv, V, Q, mQ, bQ, v⟩ := ev
  obtain ⟨th, H, R, mR, bR, h⟩ := eh
  let χ := B.indicator fun _ => (1 : ℝ≥0∞)
  have hf : ContDiff ℝ 1 f :=
    (contDiff_transportSlope _ (P.pinwheelCompletion_disjoint hs hs) r).of_le (by simp)
  have vel (p : Point) : ‖f p‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [Real.norm_eq_abs]
    exact (abs_smoothSaturation_le hr _).trans hr'
  have bound := V.lintegral_weighted_product_le H hf (k := 1 / 2) (by norm_num) vel
    (X := χ) (Y := χ) mQ mR (fun p => by
      by_cases hz : p ∈ B
      · simpa [χ, indicator_of_mem hz] using v p (fail .vertical hz).1 (fail .vertical hz).2
      · simp [χ, indicator_of_notMem hz]) (fun p => by
      by_cases hz : p ∈ B
      · simpa [χ, indicator_of_mem hz] using
          h p.swap (fail .horizontal hz).1 (fail .horizontal hz).2
      · simp [χ, indicator_of_notMem hz])
  have eqχ (p : Point) : χ p * χ p = χ p := by by_cases hz : p ∈ B <;> simp [χ, hz]
  simp_rw [eqχ] at bound
  rw [show (∫⁻ p, χ p) = volume B by simp [χ, lintegral_indicator mb], ar] at bound
  have hEA := add_nonneg (P.waste_nonneg hs hs) (Finset.sum_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (P.tile i).inclination))
  have pos : 0 ≤ C * (P.waste + P.angularEnergy) := mul_nonneg hC.le hEA
  have result := bound.trans (mul_le_mul bQ bR bot_le bot_le)
  rw [← ENNReal.ofReal_mul pos, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg pos pos)] at result
  exact result.trans_eq (by ring)

end SquarePacking.WastedSpace
