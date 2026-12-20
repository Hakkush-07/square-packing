module

public import SquarePacking.Transport.RealIncomingPhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Predicting phase with different cutoffs for the velocity and rate

A surviving path at scale r encounters inclinations at most r. If the
rate is saturated earlier, at u, only tiles in (u,r] incur the extra
error, at most a constant times r² per unit of time.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

universe u

namespace Packing

variable {ι : Type*} [Fintype ι] {a b : ℝ} (P : Packing ι a b)

/-- Number of inclinations in the interval (lo, hi], counting tiles. -/
def tiltBand (lo hi : ℝ) : ℕ :=
  (Finset.univ.filter fun i => lo < (P.tile i).inclination ∧ (P.tile i).inclination ≤ hi).card

@[simp] theorem tiltBand_self (t : ℝ) : P.tiltBand t t = 0 := by
  simp [tiltBand]

def bandWeight (t r : ℝ) (i : ι) : ℝ :=
  if t < (P.tile i).inclination ∧ (P.tile i).inclination ≤ r then r ^ 2 else 0

omit [Fintype ι] in
theorem bandWeight_nonneg (t r : ℝ) (i : ι) : 0 ≤ P.bandWeight t r i := by
  unfold bandWeight
  split <;> positivity

theorem sum_bandWeight (t r : ℝ) :
    ∑ i, P.bandWeight t r i = P.tiltBand t r * r ^ 2 := by
  rw [tiltBand,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  rfl

def bandCost (t r : ℝ) (p : Point) :=
  gapIndicator P.pinwheelCompletion p + ENNReal.ofReal (P.weightDensity (P.bandWeight t r) p)

theorem measurable_bandCost (t r : ℝ) : Measurable (P.bandCost t r) :=
  (measurable_gapIndicator _).add (by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator (P.tile i).isOpen_openTile.measurableSet)

theorem lintegral_bandCost (ha : 0 ≤ a) (hb : 0 ≤ b) (t r : ℝ) :
    (∫⁻ p, P.bandCost t r p) = ENNReal.ofReal (P.waste + P.tiltBand t r * r ^ 2) := by
  let tile := P.pinwheelCompletion
  have gap : (∫⁻ p, gapIndicator tile p) = ENNReal.ofReal P.waste := by
    rw [gapIndicator,lintegral_indicator
      (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl]
    simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ] using
      P.volume_pinwheelCompletion_uncovered ha
  have nn (p) : 0 ≤ P.weightDensity (P.bandWeight t r) p :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => P.bandWeight_nonneg ..) _
  unfold bandCost
  rw [lintegral_add_left (measurable_gapIndicator _),gap,
    ← ofReal_integral_eq_lintegral_ofReal (P.integrable_weightDensity _) (ae_of_all _ nn),
    P.integral_weightDensity,P.sum_bandWeight,
    ENNReal.ofReal_add (P.waste_nonneg ha hb) (by positivity)]

end Packing

private theorem rate_error {θ f g t r S G w : ℝ}
    (hr : r ≤ slopeCutoffAngle) (hθ : |θ| ≤ r) (hg : |g| ≤ r)
    (ht : 0 < t) (hw : 0 ≤ w) (hs : 0 < S) (hG : 0 < G)
    (sl : |f - Real.tan θ| ≤ S * w) (approx : |g - abs θ| ≤ G * w)
    (cost : ℝ) (nn : 0 ≤ cost) (pay : t < |θ| → cost = r ^ 2)
    (hsec : |1 - (Real.cos (smoothSaturation t g))⁻¹| ≤ r ^ 2) :
    |1 - Real.cos θ - f * Real.sin θ - (1 - (Real.cos (smoothSaturation t g))⁻¹)| ≤
      (S + 4 * G) * r * w + 2 * cost := by
  by_cases le : |θ| ≤ t
  · rw [show ∀ x y : ℝ, x - (1 - y) = x + (y - 1) from fun x y => by ring]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply prediction_rate_le hθ ((abs_smoothSaturation_le_self _ _).trans hg) hr hw hs.le sl
    exact (abs_smoothSaturation_sub_le ht (by rwa [abs_abs])).trans approx
  · rw [pay (lt_of_not_ge le)]
    have hc : 1 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three,← Real.cos_abs θ]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      unfold slopeCutoffAngle at hr
      linarith [Real.pi_pos]
    have hsq := pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    rw [sq_abs] at hsq
    have rp := (abs_nonneg θ).trans hθ
    apply (abs_sub ..).trans
    linarith only [vertical_drift_le hc sl,hsec,hsq,
      mul_le_mul_of_nonneg_right hθ (mul_nonneg hs.le hw),
      show 0 ≤ G * r * w by positivity]

/-- Error on a surviving trajectory when the velocity cutoff is Kτ but
the secant rate is saturated at a possibly smaller threshold t. -/
theorem exists_pinwheel_band_prediction :
    ∃ A > (0 : ℝ), ∀ {ι : Type u} [Fintype ι] {a b : ℝ} (P : Packing ι a b), 0 ≤ a → 0 ≤ b →
      ∀ {d : TransportDirection} {K τ t₀ t : ℝ}
      {F : TransverseFlow (d.velocity P.pinwheelCompletion (K * τ)) t₀},
      CostControlledFlow d P.pinwheelCompletion K τ F →
      0 < K → 0 < τ → 2 * (K * τ) ≤ 1 / 2 → K * τ ≤ slopeCutoffAngle →
      0 < t → t ≤ K * τ →
      ∀ {l}, l ∈ F.survivingLabels d P.pinwheelCompletion τ → l ∈ Icc 0 (d.width a b) → ∀ y,
      let tile := P.pinwheelCompletion
      let path := F.sectionPath l
      ‖d.phase tile (path y) - gridPhase (F.predictedLift (d.secantRate tile t) (path y))‖ₑ ≤
        ENNReal.ofReal (A * K * τ ^ 2) + ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ s in Iic y, P.bandCost t (K * τ) (d.physical (path s)) := by
  obtain ⟨S,hS,slope⟩ := exists_averagedSlope_tan_bound.{u}
  obtain ⟨_,G,_,hG,incl⟩ := exists_averagedInclination_bounds.{u}
  let L := S + 4 * G
  have hL : 0 < L := by unfold L; positivity
  refine ⟨4 * Real.pi * L,by positivity,?_⟩
  intro ι _ a b P ha hb d K τ t₀ t F H hK hτ hv hc ht htr l hl hx y tile path
  have hd := P.pinwheelCompletion_disjoint ha hb
  let c := min t₀ y
  have hct : c ≤ t₀ := min_le_left ..
  have hcy : c ≤ y := min_le_right ..
  let r := K * τ
  let v (s : ℝ) := d.secantRate tile t (path s)
  let p (s : ℝ) := d.physical (path s)
  have cont : Continuous v := ((contDiff_transportSecant tile hd ht
    (by linarith [Real.pi_gt_three])).continuous.comp
      (d.physical.continuous.comp (F.continuous_sectionPath l))).neg.div_const 2
  have sec (s : ℝ) : |v s| ≤ r ^ 2 := by
    have cap : |averagedInclination tile (p s)| ≤ r := (H.along_trajectory s l hl.1).1
    have z := transportSecant_bounds tile hd ht (by linarith) (p s)
    have sq := pow_le_pow_left₀ (abs_nonneg _) cap 2
    rw [sq_abs] at sq
    change |-(transportSecant tile t (p s)) / 2| ≤ _
    rw [abs_div,abs_neg,abs_of_nonneg z.1,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [sq,z.2.1]
  have gap (s : ℝ) (hs : ∀ i, p s ∉ (tile i).closedTile) :
      ENNReal.ofReal |1 - v s| ≤ 2 * P.bandCost t r (p s) := by
    have g : gapIndicator tile (p s) = 1 := indicator_of_mem
      (show p s ∈ (⋃ i, (tile i).closedTile)ᶜ by simpa using hs) _
    apply le_trans _ (mul_le_mul_right (le_add_right (le_refl (gapIndicator tile (p s)))) 2)
    rw [g,mul_one,← ENNReal.ofReal_ofNat (n := 2)]
    apply ENNReal.ofReal_le_ofReal
    have rp : 0 < r := mul_pos hK hτ
    have ru : r ≤ 1 := by unfold r; linarith
    nlinarith [abs_sub 1 (v s),sec s,abs_one (α := ℝ)]
  have hp := H.phase_increment_of_cost hd hl hK hτ hv hc hL.le cont
    (D := fun s => 2 * P.bandCost t r (p s)) gap (fun s i hi => by
      let θ := (d.sectionTile (tile i)).angle
      have hi' := (tile i).openTile_subset_closedTile hi
      have hat := H.along_trajectory s l hl.1
      have cap : (tile i).inclination ≤ r := hat.2.2.2 i hi'
      have eq : |θ| = (tile i).inclination := d.abs_sectionTile_angle _
      let w := d.wasteDensity tile (path s)
      have sl : |-(d.velocity tile r (path s)) - Real.tan θ| ≤ S * w.toReal := by
        unfold θ
        rw [d.abs_velocity_tan_error]
        change |transportSlope tile r (p s) - _| ≤ _
        rw [show transportSlope tile r (p s) = averagedSlope tile (p s) from hat.2.1]
        exact slope _ tile hd i _ hi' (cap.trans hc)
      have ap := (incl _ tile hd i _ hi').2
      rw [← eq] at ap
      let cost := P.weightDensity (P.bandWeight t r) (p s)
      have nn : 0 ≤ cost :=
        Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => P.bandWeight_nonneg ..) _
      have pay : t < |θ| → cost = r ^ 2 := by
        rw [eq]
        intro gt
        cases i with
        | inl j =>
          unfold cost
          rw [P.weightDensity_of_mem _ (i := j) hi, Packing.bandWeight,ite_eq_left ⟨gt,cap⟩]
        | inr z =>
          have z0 : (tile (.inr z)).inclination = 0 :=
            gridSquare_inclination (z.1.gridIndex z.2)
          exact (gt.not_ge (z0.le.trans ht.le)).elim
      have veq : v s = 1 - (Real.cos (smoothSaturation t (averagedInclination tile (p s))))⁻¹ := by
        dsimp only [v,TransportDirection.secantRate,transportSecant,p]; ring
      have h := rate_error (g := averagedInclination tile (p s)) hc (eq.trans_le cap)
        hat.1 ht ENNReal.toReal_nonneg hS hG sl ap
        cost nn pay (veq ▸ sec s)
      rw [← veq] at h
      apply (ENNReal.ofReal_le_ofReal h).trans
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal
          (show w ≠ ⊤ from localWaste_ne_top _ _ _),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat]
      exact add_le_add le_rfl (mul_le_mul_right le_add_self _)) hcy
  have hx' : F.position c l ∈ Icc 0 (d.width a b) := by
    rw [(H.exterior_section hd hct).1 l]
    exact hx
  rw [F.incoming_pinwheel_phase P ha hb d hl
    (hct.trans (H.exterior_time.le.trans (by norm_num))) hx', one_mul] at hp
  have zero (s : ℝ) (hs : s ≤ t₀) : v s = 0 := by
    have he := H.exterior_inclination s hs (F.position s l)
    simp [v, TransportDirection.secantRate, transportSecant, path,
      TransverseFlow.sectionPath, tile, he]
  have hi : F.predictedLift (d.secantRate tile t) (path y) = ∫ u in c..y, v u := by
    change F.predictedLift _ (F.position y l, y) = _
    rw [TransverseFlow.predictedLift, TransverseFlow.rateIntegral, F.label_position]
    change (∫ u in t₀..y, v u) = ∫ u in c..y, v u
    rcases le_total t₀ y with h | h
    · rw [show c = t₀ from min_eq_left h]
    · rw [show c = y from min_eq_right h, intervalIntegral.integral_same,
        intervalIntegral.integral_of_ge h, setIntegral_congr_fun measurableSet_Ioc
          (fun u (hu : u ∈ Ioc y t₀) => zero u hu.2)]
      simp
  rw [hi]
  rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),← mul_assoc,
    show ENNReal.ofReal (2 * Real.pi) * 2 = ENNReal.ofReal (4 * Real.pi) by
      simp [ENNReal.ofReal_mul]; ring] at hp
  exact hp.trans (add_le_add (min_le_left ..)
    (mul_le_mul_right (lintegral_mono_set Ioc_subset_Iic_self) _))

end SquarePacking
