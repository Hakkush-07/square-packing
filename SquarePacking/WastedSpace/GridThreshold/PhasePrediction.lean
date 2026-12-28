module

public import SquarePacking.WastedSpace.GridThreshold.PhaseTransport
public import SquarePacking.Transport.RealIncomingPhase
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Prediction of the grid phases on each physical section

The speed is the average of capped excess secants. Surviving paths avoid
lateral edges, so their phase errors can be integrated through the packing.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

/-- The signed rate of the phase lift in the coordinates of a transport direction. -/
def gridPhaseRate {ι : Type*} (d : TransportDirection) (tile : ι → UnitSquare)
    (τ : ℝ) (p : Point) : ℝ := -gridPhaseSpeed tile τ (d.physical p)

theorem contDiff_gridPhaseRate {ι : Type*} (d : TransportDirection) (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ) :
    ContDiff ℝ ∞ (gridPhaseRate d tile τ) :=
  ((contDiff_gridPhaseSpeed tile hd ht).comp d.physical.toContinuousLinearEquiv.contDiff).neg

theorem exists_prediction_density :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare)
      (_ : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
      (d : TransportDirection) {ε : ℝ}, 0 < ε → ε ≤ 1 / 256 →
      let τ := Real.sqrt ε
      let b := d.velocity tile (2 * τ)
      ∀ {s : ℝ} (F : TransverseFlow b s) {l : ℝ}, l ∈ F.survivingLabels d tile 1 →
        (∀ t i, d.physical (F.sectionPath l t) ∈ (tile i).closedTile → (tile i).inclination < τ) →
        ∀ y ≥ s,
        ‖d.phase tile (F.sectionPath l y) -
          d.phase tile (F.sectionPath l s) * gridPhase (F.predictedLift (gridPhaseRate d tile τ)
            (F.sectionPath l y))‖ₑ ≤
          ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Iic y,
            ENNReal.ofReal C * d.wasteDensity tile (F.sectionPath l t) +
            2 * gapIndicator tile (d.physical (F.sectionPath l t)) := by
  obtain ⟨V, hV, slope⟩ := exists_gridPhaseSlope_error
  obtain ⟨J, hJ, speed⟩ := exists_gridPhaseSpeed_secant_error
  refine ⟨J + V, add_pos hJ hV, ?_⟩
  intro ι tile hd d ε he hes τ b s F l hl good y hy
  let q := gridPhaseRate d tile τ
  let path := F.sectionPath l
  have ht : 0 < τ := Real.sqrt_pos_of_pos he
  have sq : τ ^ 2 = ε := Real.sq_sqrt he.le
  have small : τ ≤ 1 / 16 := by nlinarith
  have hτ : τ ≤ slopeCutoffAngle := by unfold slopeCutoffAngle; linarith [Real.two_le_pi]
  let D (p : Point) := ENNReal.ofReal (J + V) * d.wasteDensity tile p +
    2 * gapIndicator tile (d.physical p)
  have err := F.phase_increment_le hd hl
    (fun p => (d.norm_velocity_le tile (by positivity : 0 < 2 * τ) p).trans (by linarith))
    (fun t i hi => (good t i ((tile i).openTile_subset_closedTile
      (by rwa [d.openTile_sectionTile] at hi))).le.trans hτ)
    ((contDiff_gridPhaseRate d tile hd ht.le).continuous.comp (F.continuous_sectionPath l))
    (W := D ∘ path) (a := s) (c := y)
  have gap (t) (h : ∀ i, path t ∉ (d.sectionTile (tile i)).closedTile) :
      ENNReal.ofReal |1 - q (path t)| ≤ D (path t) := by
    have H : d.physical (path t) ∉ ⋃ i, (tile i).closedTile := by
      intro H
      obtain ⟨i, hi⟩ := mem_iUnion.mp H
      exact h i (by rwa [d.closedTile_sectionTile])
    have cap := abs_gridPhaseSpeed_le tile hd ht.le (d.physical (path t))
    have r : |1 - q (path t)| ≤ 2 := by
      change |1 - -gridPhaseSpeed tile τ _| ≤ _
      linarith only [(abs_le.mp cap).1, (abs_le.mp cap).2, sq, hes,
        abs_sub 1 (-gridPhaseSpeed tile τ (d.physical (path t))), abs_neg
          (gridPhaseSpeed tile τ (d.physical (path t))), abs_one (α := ℝ), cap]
    apply (ENNReal.ofReal_le_ofReal r).trans
    have exactGap : gapIndicator tile (d.physical (path t)) = 1 :=
      indicator_of_mem (show d.physical (path t) ∈ _ᶜ from H) _
    simp only [D, exactGap, mul_one, ENNReal.ofReal_ofNat, le_add_self]
  have inside (t i) (hi : path t ∈ (d.sectionTile (tile i)).openTile) :
      let θ := (d.sectionTile (tile i)).angle
      ENNReal.ofReal |1 - Real.cos θ - (-b (path t)) * Real.sin θ - q (path t)| ≤ D (path t) := by
    let p := path t
    let θ := (d.sectionTile (tile i)).angle
    let w := (d.wasteDensity tile p).toReal
    have hp : d.physical p ∈ (tile i).closedTile :=
      (tile i).openTile_subset_closedTile (by rwa [d.openTile_sectionTile] at hi)
    have inc := (good t i hp).le
    have ang : |θ| ≤ τ := (d.abs_sectionTile_angle _).trans_le inc
    have sn := (Real.abs_sin_le_abs (x := θ)).trans ang
    have cθ : Real.cos θ = Real.cos (tile i).inclination := by
      rw [← Real.cos_abs θ, d.abs_sectionTile_angle]
    have hc : Real.cos θ ≠ 0 := by
      apply (Real.cos_pos_of_mem_Ioo _).ne'
      have bd := abs_le.mp ang
      constructor <;> linarith [Real.two_le_pi]
    have L : |-b p - Real.tan θ| ≤ V * w := by
      rw [show |-b p - Real.tan θ| = _ from d.abs_velocity_tan_error tile (2 * τ) (tile i) p]
      exact slope tile hd ht hτ i _ hp inc
    have Q := speed tile hd he (by linarith) i _ hp inc
    change |gridPhaseSpeed tile τ (d.physical p) - (1 / Real.cos (tile i).inclination - 1)| ≤
      J * τ * w at Q
    rw [← cθ] at Q
    have alg : 1 - Real.cos θ - (-b p) * Real.sin θ - q p =
        (gridPhaseSpeed tile τ (d.physical p) - (1 / Real.cos θ - 1)) -
          (-b p - Real.tan θ) * Real.sin θ := by
      dsimp only [q, gridPhaseRate]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc]
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    have hw : 0 ≤ w := ENNReal.toReal_nonneg
    have term := mul_le_mul L sn (abs_nonneg _) (mul_nonneg hV.le hw)
    have total : |1 - Real.cos θ - (-b p) * Real.sin θ - q p| ≤ (J + V) * w := by
      rw [alg]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      nlinarith only [Q, term, mul_nonneg (mul_nonneg (add_pos hJ hV).le hw)
        (show 0 ≤ 1 - τ by linarith)]
    apply (ENNReal.ofReal_le_ofReal total).trans (le_add_right _)
    dsimp only [w]
    rw [ENNReal.ofReal_mul (add_pos hJ hV).le, ENNReal.ofReal_toReal
      (show d.wasteDensity tile p ≠ ⊤ from localWaste_ne_top _ _ _)]
  have bound := err gap inside hy
  have lift : F.predictedLift q (path y) = ∫ t in s..y, q (path t) := by
    simp [path, TransverseFlow.sectionPath, TransverseFlow.predictedLift,
      TransverseFlow.rateIntegral, F.label_position]
  change ‖d.phase tile (path y) - d.phase tile (path s) *
    gridPhase (∫ t in s..y, q (path t))‖ₑ ≤ _ at bound
  rw [← lift] at bound
  exact bound.trans (mul_le_mul_right (lintegral_mono_set Ioc_subset_Iic_self) _)

/-- Capping the chordal error at u charges exceptional paths at most u
each. The good paths still cost only a constant times the waste. -/
theorem exists_capped_section_prediction :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (d : TransportDirection),
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s),
        s < -10 ∧ (∀ t ≤ s, ∀ l, averagedInclination tile (d.physical (l, t)) = 0) ∧
        ∀ y ≥ 0, ∀ u ≥ (0 : ℝ), (∫⁻ x in Icc 0 a, min (ENNReal.ofReal u)
          ‖d.phase tile (x, y) -
          gridPhase (F.predictedLift (gridPhaseRate d tile τ) (x, y))‖ₑ) ≤
          ENNReal.ofReal (C * (P.waste + u * (P.waste + AboveInt.nonSlitWaste P ε / τ))) := by
  obtain ⟨A, η, hA, hη, flows⟩ := exists_gridPhase_surviving_labels
  obtain ⟨B, hB, estimate⟩ := exists_prediction_density
  obtain ⟨J, hJ, distortion⟩ := exists_gridVelocity_variation
  obtain ⟨H, hH, disp⟩ := exists_flow_displacement_bound.{0}
  let d₀ := (diskArea 10).toReal
  let L := (2 * H + J) + 8 * Real.pi * (B * d₀ + 2)
  let C := A + L
  have hd₀ : 0 ≤ d₀ := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨C, min η (1 / 256), by dsimp [C]; positivity, lt_min hη (by norm_num), ?_⟩
  intro n a ε ha he hes P d tile τ
  obtain ⟨s, F, G, hs, mG, subG, incoming, loss, good⟩ :=
    flows ha he (hes.trans (min_le_left ..)) P d
  refine ⟨s, F, hs, incoming, ?_⟩
  intro y hy u hu
  let q := gridPhaseRate d tile τ
  let b := d.velocity tile (2 * τ)
  let D (p : Point) := ENNReal.ofReal B * d.wasteDensity tile p +
    2 * gapIndicator tile (d.physical p)
  let e (x : ℝ) := ‖d.phase tile (x, y) - gridPhase (F.predictedLift q (x, y))‖ₑ
  let E := P.waste
  let T := E + AboveInt.nonSlitWaste P ε / τ
  let pad := H * E
  let bad := Gᶜ ∪ (Icc (-pad) 0 ∪ Icc a (a + pad))
  let S := G ∩ Icc 0 a
  have ht : 0 ≤ τ := Real.sqrt_nonneg ε
  have hE : 0 ≤ E := P.waste_nonneg ha ha
  have hY : 0 ≤ AboveInt.nonSlitWaste P ε / τ := div_nonneg ENNReal.toReal_nonneg ht
  have hT : 0 ≤ T := add_nonneg hE hY
  have hpad : 0 ≤ pad := mul_nonneg hH.le hE
  have hd := P.pinwheelCompletion_disjoint ha ha
  have hb : ContDiff ℝ 1 b := (d.contDiff_velocity tile hd _).of_le (by simp)
  have hw := P.volume_pinwheelCompletion_uncovered ha
  have hf := hw ▸ ENNReal.ofReal_ne_top (r := E)
  have mD : Measurable D := (measurable_const.mul (d.measurable_wasteDensity tile)).add
    (measurable_const.mul ((measurable_gapIndicator tile).comp d.physical.continuous.measurable))
  have mBad : MeasurableSet bad := mG.compl.union (measurableSet_Icc.union measurableSet_Icc)
  have mS : MeasurableSet S := mG.inter measurableSet_Icc
  have covers : Icc 0 a ⊆ F.position y '' bad ∪ F.position y '' S := by
    intro x hx
    let l := F.label (x, y)
    have px : F.position y l = x := F.position_label (x, y)
    by_cases hg : l ∈ G
    · by_cases h : l ∈ Icc 0 a
      · exact Or.inr ⟨l, ⟨hg, h⟩, px⟩
      · have move := disp _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
          P.pinwheelCompletion_tilted hf d _ s F l s y
        rw [F.initial, px, hw, ENNReal.toReal_ofReal hE] at move
        refine Or.inl ⟨l, Or.inr ?_, px⟩
        rcases not_and_or.mp h with lo | hi
        · exact Or.inl ⟨by dsimp [pad]; linarith [(abs_le.mp move).2, hx.1], le_of_not_ge lo⟩
        · exact Or.inr ⟨le_of_not_ge hi, by dsimp [pad]; linarith [(abs_le.mp move).1, hx.2]⟩
    · exact Or.inl ⟨l, Or.inl hg, px⟩
  have badArea : volume (F.position y '' bad) ≤ ENNReal.ofReal (A * T + (2 * H + J) * E) := by
    apply (F.section_image_le hb mBad y).trans
    have sides : volume (Icc (-pad) 0 ∪ Icc a (a + pad)) ≤ ENNReal.ofReal (2 * pad) := by
      apply (measure_union_le ..).trans
      rw [Real.volume_Icc, Real.volume_Icc, zero_sub, neg_neg, add_sub_cancel_left,
        ← ENNReal.ofReal_add hpad hpad, two_mul]
    apply (add_le_add ((measure_union_le ..).trans (add_le_add loss sides))
      (distortion ha P d _)).trans_eq
    change ENNReal.ofReal (A * T) + ENNReal.ofReal (2 * pad) + ENNReal.ofReal (J * E) = _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [pad]; ring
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
  have goodMass : (∫⁻ x in F.position y '' S, e x) ≤
      ENNReal.ofReal (8 * Real.pi * ((B * d₀ + 2) * E)) := by
    have pt (x) (hx : x ∈ F.position y '' S) : e x ≤ ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ t in Iic y, D (F.position t (F.label (x, y)), t) := by
      obtain ⟨l, hl, rfl⟩ := hx
      have err := estimate tile hd d he (hes.trans (min_le_right ..)) F (subG hl.1)
        (fun t => (good l hl.1 t).2) y (by linarith)
      have width : d.width a a = a := by cases d <;> rfl
      have start := F.incoming_pinwheel_phase P ha ha d (subG hl.1) (by linarith : s ≤ 0)
        (by rw [F.initial, width]; exact hl.2)
      rw [start, one_mul] at err
      simpa only [e, q, D, TransverseFlow.sectionPath, F.label_position] using err
    have trunc : (∫⁻ t in Iic y, ∫⁻ x, D (x, t)) ≤ ∫⁻ p, D p := by
      apply (setLIntegral_le_lintegral _ _).trans_eq
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ mD.aemeasurable]
    have imS : MeasurableSet (F.position y '' S) :=
      (F.sectionEquiv y).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr mS
    apply (setLIntegral_mono' imS pt).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have occ := F.occupation hb mS (fun t l hl => (good l hl.1 t).1) y mD
    apply (mul_le_mul_right (occ.trans (mul_le_mul_right trunc 4)) _).trans_eq
    rw [mass, ← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have badMass : (∫⁻ x in F.position y '' bad, min (ENNReal.ofReal u) (e x)) ≤
      ENNReal.ofReal u * ENNReal.ofReal (A * T + (2 * H + J) * E) := by
    apply (lintegral_mono (fun _ => min_le_left ..)).trans
    simpa only [setLIntegral_const] using mul_le_mul_right badArea (ENNReal.ofReal u)
  change (∫⁻ x in Icc 0 a, min (ENNReal.ofReal u) (e x)) ≤ _
  apply (lintegral_mono_set covers).trans ((lintegral_union_le ..).trans
    ((add_le_add badMass ((lintegral_mono (fun _ => min_le_right ..)).trans goodMass)).trans ?_))
  rw [← ENNReal.ofReal_mul hu,← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have le : E ≤ T := le_add_of_nonneg_right hY
  have c₁ : A * T + (2 * H + J) * E ≤ C * T := by
    have extra : 0 ≤ (8 * Real.pi * (B * d₀ + 2)) * T := by positivity
    unfold C L
    linarith only [extra,mul_le_mul_of_nonneg_left le (show 0 ≤ 2 * H + J by positivity)]
  have c₂ : 8 * Real.pi * ((B * d₀ + 2) * E) ≤ C * E := by
    unfold C L
    linarith only [show 0 ≤ (A + (2 * H + J)) * E by positivity]
  change _ ≤ C * (E + u * T)
  linarith only [mul_le_mul_of_nonneg_left c₁ hu,c₂]

/-- The transported phase predicts the horizontal or vertical tile phase in every
board section at nonnegative time. Only off-slit waste pays the inverse cutoff. -/
theorem exists_gridPhase_section_prediction :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (d : TransportDirection),
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s),
        s < -10 ∧ (∀ t ≤ s, ∀ l, averagedInclination tile (d.physical (l, t)) = 0) ∧
        ∀ y ≥ 0, (∫⁻ x in Icc 0 a, ‖d.phase tile (x, y) -
          gridPhase (F.predictedLift (gridPhaseRate d tile τ) (x, y))‖ₑ) ≤
          ENNReal.ofReal (C * (P.waste + AboveInt.nonSlitWaste P ε / τ)) := by
  obtain ⟨C,η,hC,hη,cap⟩ := exists_capped_section_prediction
  refine ⟨3 * C,η,by positivity,hη,?_⟩
  intro n a ε ha he small P d tile τ
  obtain ⟨s,F,hs,incoming,le⟩ := cap ha he small P d
  refine ⟨s,F,hs,incoming,?_⟩
  intro y hy
  apply le_trans _ ((le y hy 2 (by norm_num)).trans ?_)
  · apply lintegral_mono
    intro x
    refine le_min ?_ le_rfl
    dsimp only
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (norm_sub_le ..).trans
    simp only [TransportDirection.phase, norm_gridPhase]; norm_num
  apply ENNReal.ofReal_le_ofReal
  have nn : 0 ≤ AboveInt.nonSlitWaste P ε / Real.sqrt ε :=
    div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  dsimp only [τ]
  linarith only [mul_nonneg hC.le nn]

end SquarePacking.WastedSpace
