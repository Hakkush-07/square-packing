module

public import SquarePacking.WastedSpace.GridThreshold.PhaseTranslation
public import SquarePacking.WastedSpace.GridThreshold.FourierCells
public import SquarePacking.Fourier.MollifiedPhases
public import SquarePacking.Fourier.DiagonalMoment
public import SquarePacking.Fourier.IncomingMode

/-! # The centre error of the smoothed diagonal test

Average the translated two-coordinate predictions with the same probability
kernel in every tile. The kernel is supported on shifts already controlled
by the section and derivative estimates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

open Fourier

private theorem diagonal_average_error (κ : Measure Point) [IsProbabilityMeasure κ]
    {Z : Point → ℂ × ℂ} (mz : Measurable Z) (norm : ∀ p, ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1)
    (x y : ℂ) (hy : ‖y‖ = 1) (p : Point) :
    ‖1 - x * y * averagedInverseMode κ Z 1 1 p‖ₑ ≤
      ∫⁻ e, ‖x - (Z (p + e)).1‖ₑ + ‖y - (Z (p + e)).2‖ₑ ∂κ := by
  let f (e : Point) := ((Z (p + e)).1 * (Z (p + e)).2)⁻¹
  have M : Measurable (fun e => Z (p + e)) := mz.comp (measurable_const.add measurable_id)
  have mf : Measurable f := (M.fst.mul M.snd).inv
  have int : Integrable f κ := Integrable.of_bound mf.aestronglyMeasurable 1
    (ae_of_all _ fun e => by simp [f, (norm _).1, (norm _).2])
  have eqn : 1 - x * y * averagedInverseMode κ Z 1 1 p =
      ∫ e, 1 - x * y * f e ∂κ := by
    rw [integral_sub (integrable_const _) (int.const_mul _), integral_const_mul]
    simp [averagedInverseMode, f]
  rw [eqn]
  apply (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun e => ?_)
  have b := diagonal_phase_error (z := x) hy (norm (p + e)).1 (norm (p + e)).2
  simpa only [f, mul_inv_rev, div_eq_mul_inv, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), mul_comm, mul_left_comm, mul_assoc] using
    ENNReal.ofReal_le_ofReal b

private theorem center_cost_le {n : ℕ} {a t : ℝ} (P : Packing (Fin n) a a)
    (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Icc 0 1) (supp : ∀ i, t < (P.tile i).inclination → w i = 0)
    (κ : Measure Point) [IsProbabilityMeasure κ] {Z : Point → ℂ × ℂ} (mz : Measurable Z)
    (norm : ∀ p, ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1) {B : ℝ≥0∞}
    (pred : ∀ᵐ e ∂κ, ∀ d : TransportDirection,
      (∫⁻ p in rect a a, ENNReal.ofReal (P.smallAngleDensity t p) *
        ‖d.component (P.centerPhase p) - d.component (Z (p + e))‖ₑ) ≤ B) :
    ENNReal.ofReal (∑ i, w i * (P.tile i).inclination ^ 2 *
      ‖1 - centerMode (P.tile i) 1 1 * ∫ p in (P.tile i).closedTile,
        averagedInverseMode κ Z 1 1 p‖) ≤ 2 * B := by
  classical
  let ψ := averagedInverseMode κ Z 1 1
  let ρ (p : Point) := ENNReal.ofReal (P.smallAngleDensity t p)
  let err (p e : Point) := ‖(P.centerPhase p).1 - (Z (p + e)).1‖ₑ +
    ‖(P.centerPhase p).2 - (Z (p + e)).2‖ₑ
  let T (p : Point) := ∫⁻ e, err p e ∂κ
  have mρ : Measurable ρ := (P.measurable_smallAngleDensity t).ennreal_ofReal
  have me : Measurable (fun z : Point × Point => err z.1 z.2) := by
    have z : Measurable (fun u : Point × Point => Z (u.1 + u.2)) :=
      mz.comp (measurable_fst.add measurable_snd)
    have c : Measurable (fun u : Point × Point => P.centerPhase u.1) :=
      P.measurable_centerPhase.comp measurable_fst
    exact (c.fst.sub z.fst).eNorm.add (c.snd.sub z.snd).eNorm
  have mT : Measurable T := me.lintegral_prod_right'
  have mi (i : Fin n) := (P.tile i).isOpen_openTile.measurableSet
  let b (i : Fin n) := w i * (P.tile i).inclination ^ 2
  have bp (i) : 0 ≤ b i := mul_nonneg (hw i).1 (sq_nonneg _)
  have tile (i : Fin n) : ENNReal.ofReal (b i *
      ‖1 - centerMode (P.tile i) 1 1 * ∫ p in (P.tile i).closedTile, ψ p‖) ≤
      ∫⁻ p in (P.tile i).openTile, ρ p * T p := by
    let q := P.tile i
    let ζ := centerMode q 1 1
    have mψ : Measurable ψ := measurable_averagedInverseMode κ mz 1 1
    have iψ : IntegrableOn ψ q.openTile := IntegrableOn.of_bound (by simp) mψ.aestronglyMeasurable 1
      (ae_of_all _ fun p => norm_averagedInverseMode_le κ norm 1 1 p)
    have one : IntegrableOn (fun _ : Point => (1 : ℂ)) q.openTile :=
      integrableOn_const (by simp)
    have re : 1 - ζ * (∫ p in q.closedTile, ψ p) = ∫ p in q.openTile, 1 - ζ * ψ p := by
      rw [setIntegral_congr_set q.closedTile_ae_eq_openTile,
        integral_sub one (iψ.const_mul _), integral_const_mul, setIntegral_const]
      simp [measureReal_def]
    change ENNReal.ofReal (b i * ‖1 - ζ * ∫ p in q.closedTile, ψ p‖) ≤ _
    rw [ENNReal.ofReal_mul (bp i), ofReal_norm, re]
    have bound : ‖∫ p in q.openTile, 1 - ζ * ψ p‖ₑ ≤ ∫⁻ p in q.openTile, T p := by
      apply (eNorm_integral_le_lintegral_eNorm _).trans
      apply setLIntegral_mono' (mi i)
      intro p hp
      have H := P.centerPhase_of_mem hp
      let x := gridPhase (q.center.1 - 1 / 2)
      let y := gridPhase (q.center.2 - 1 / 2)
      have mode₁ (u : ℝ) : mode 1 u = gridPhase u := by
        simpa only [Int.cast_one, zpow_one] using mode_int_eq_zpow 1 u
      have hζ : ζ = x * y := by simp [ζ, x, y, centerMode, planeMode, mode₁, mul_comm]
      simp only [T, err, H, hζ]
      exact diagonal_average_error κ mz norm x y (norm_gridPhase _) p
    apply (mul_le_mul_right bound _).trans
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (mi i)
    intro p hp
    apply mul_le_mul_left _ _
    apply ENNReal.ofReal_le_ofReal
    change b i ≤ P.weightDensity _ p
    rw [P.weightDensity_of_mem _ hp]
    dsimp only [b]
    split
    · exact mul_le_of_le_one_left (sq_nonneg _) (hw i).2
    · rw [supp i (lt_of_not_ge ‹_›), zero_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (bp i) (norm_nonneg _))]
  apply (Finset.sum_le_sum (fun i _ => tile i)).trans
  have disj : Pairwise fun i j => Disjoint (P.tile i).openTile (P.tile j).openTile := P.disjoint
  have split := lintegral_iUnion (μ := (volume : Measure Point)) (fun i => mi i) disj
    (fun p => ρ p * T p)
  rw [tsum_fintype] at split
  rw [← split]
  apply (lintegral_mono_set (iUnion_subset (fun i => (P.tile i).openTile_subset_closedTile.trans
    (P.contained i)))).trans
  let μ := (volume : Measure Point).restrict (rect a a)
  have swap : (∫⁻ p, ρ p * T p ∂μ) = ∫⁻ e, ∫⁻ p, ρ p * err p e ∂μ ∂κ := by
    change (∫⁻ p, ρ p * (∫⁻ e, err p e ∂κ) ∂μ) = _
    have point (p) : ρ p * (∫⁻ e, err p e ∂κ) = ∫⁻ e, ρ p * err p e ∂κ := by
      exact (lintegral_const_mul' (μ := κ) (ρ p) (fun e => err p e) ENNReal.ofReal_ne_top).symm
    simp_rw [point]
    have joint : Measurable (fun u : Point × Point => ρ u.1 * err u.1 u.2) :=
      (mρ.comp measurable_fst).mul me
    exact lintegral_lintegral_swap (μ := μ) (ν := κ) joint.aemeasurable
  change (∫⁻ p, ρ p * T p ∂μ) ≤ _
  rw [swap]
  calc
    _ ≤ ∫⁻ _ : Point, B + B ∂κ := by
      apply lintegral_mono_ae
      filter_upwards [pred] with e he
      have mz' := mz.comp (measurable_id.add_const e)
      have m₁ : Measurable (fun p : Point => ρ p * ‖(P.centerPhase p).1 - (Z (p + e)).1‖ₑ) :=
        mρ.mul (P.measurable_centerPhase.fst.sub mz'.fst).eNorm
      simp only [err, mul_add]
      rw [lintegral_add_left m₁]
      exact add_le_add (he .horizontal) (he .vertical)
    _ = 2 * B := by simp [two_mul]

/-- The two predicted phases, pulled back from their section coordinates to the board. -/
def gridPredictedPhases {ι : Type*} (tile : ι → UnitSquare) (τ : ℝ)
    {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d))
    (p : Point) : ℂ × ℂ :=
  (gridPhase ((F .horizontal).predictedLift (gridPhaseRate .horizontal tile τ) p.swap),
   gridPhase ((F .vertical).predictedLift (gridPhaseRate .vertical tile τ) p))

/-- The physical Fourier phase obtained by averaging the inverse of the two predictions. -/
def gridSmoothedPhase {ι : Type*} (tile : ι → UnitSquare) (ε : ℝ) {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * Real.sqrt ε)) (s d)) :
    Point → ℂ :=
  averagedInverseMode (detectorMollifier (1 / ε)) (gridPredictedPhases tile (Real.sqrt ε) F) 1 1

private theorem lintegral_square_physical (a : ℝ) (d : TransportDirection) (f : Point → ℝ≥0∞) :
    (∫⁻ p in rect a a, f p) = ∫⁻ p in rect a a, f (d.physical p) := by
  have m : MeasurableSet (rect a a) := measurableSet_Icc.prod measurableSet_Icc
  rw [← lintegral_indicator m, ← lintegral_indicator m,
    ← d.lintegral_physical ((rect a a).indicator f)]
  apply lintegral_congr
  intro p
  have mem : d.physical p ∈ rect a a ↔ p ∈ rect a a := by
    cases d with
    | vertical => rfl
    | horizontal => exact and_comm
  by_cases h : p ∈ rect a a
  · simp only [indicator_of_mem h, indicator_of_mem (mem.mpr h)]
  · simp only [indicator_of_notMem h, indicator_of_notMem (mt mem.mp h)]

/-- For the explicit mollified phase all the centre errors already have the required
bound. The smoothness, norm, bounded first derivative and incoming value hold for
that same phase. -/
theorem exists_gridSmoothedPhase_center_bound {K : ℝ} (hK : 0 < K) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ P : Packing (Fin n) a a,
      let tile := P.pinwheelCompletion
      ∃ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * Real.sqrt ε)) (s d)),
        let ψ := gridSmoothedPhase tile ε F
        ContDiff ℝ 2 ψ ∧ (∀ p, ‖ψ p‖ ≤ 1) ∧
        (∃ S ≥ (0 : ℝ), ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) ∧
        (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) ∧
        (∑ i, gridCutoff K ε (P.tile i) * (P.tile i).inclination ^ 2 *
          ‖1 - centerMode (P.tile i) 1 1 * ∫ p in (P.tile i).closedTile, ψ p‖) ≤
        C * (ε * P.waste ^ 2 + Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε) := by
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by dsimp [R, AboveInt.slitThresholdConst]; positivity
  obtain ⟨B, η, hB, hη, centers⟩ := exists_gridPhase_shifted_centers R hR
  refine ⟨2 * B, min η 1, by positivity, lt_min hη zero_lt_one, ?_⟩
  intro n a ε ha he hes P tile
  let τ := Real.sqrt ε
  let W := ε * P.waste ^ 2 + τ * P.waste * AboveInt.nonSlitWaste P ε
  let κ := detectorMollifier (1 / ε)
  have ht := Real.sqrt_nonneg ε
  have hE := P.waste_nonneg ha ha
  have hY : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have Wpos : 0 ≤ W := by dsimp [W, τ]; positivity
  obtain ⟨s, F, ext, pred⟩ := centers ha he (hes.trans (min_le_left ..)) P
  let Z := gridPredictedPhases tile τ F
  let ψ := gridSmoothedPhase tile ε F
  refine ⟨s, F, ?_⟩
  have hd := P.pinwheelCompletion_disjoint ha ha
  have cb (d : TransportDirection) : ContDiff ℝ 1 (d.velocity tile (2 * τ)) :=
    (d.contDiff_velocity tile hd _).of_le (by simp)
  have cr (d : TransportDirection) : ContDiff ℝ 1 (gridPhaseRate d tile τ) :=
    (contDiff_gridPhaseRate d tile hd ht).of_le (by simp)
  have cl (d : TransportDirection) : Continuous ((F d).predictedLift (gridPhaseRate d tile τ)) :=
    continuous_iff_continuousAt.mpr fun p => ((F d).hasFDerivAt_predictedLift (cb d) (cr d) p
      ).continuousAt
  have cZ : Continuous Z :=
    ((continuous_gridPhase.comp (cl .horizontal)).comp continuous_swap).prodMk
      (continuous_gridPhase.comp (cl .vertical))
  have norms (p : Point) : ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1 := ⟨norm_gridPhase _, norm_gridPhase _⟩
  obtain ⟨prob, support⟩ := detectorMollifier_probability (one_div_pos.mpr he)
  let : IsProbabilityMeasure κ := prob
  have unit (p : Point) : ‖(Z p).1 * (Z p).2‖ = 1 := by
    rw [norm_mul, (norms _).1, (norms _).2, mul_one]
  have cont : Continuous (fun p => ((Z p).1 * (Z p).2)⁻¹) :=
    (cZ.fst.mul cZ.snd).inv₀ (fun p => norm_ne_zero_iff.mp ((unit p).trans_ne one_ne_zero))
  obtain ⟨S, hS, smooth⟩ := exists_mollified_physical_bounds
  obtain ⟨cψ, nψ, bound⟩ := smooth (L := 1) (one_div_pos.mpr he) zero_lt_one
    (by simpa using (one_le_div he).mpr (hes.trans (min_le_right ..))) cont
    (fun p => by rw [norm_inv, unit, inv_one])
  have eqn : ψ = spatialConvolution (fun p => ((Z p).1 * (Z p).2)⁻¹)
      (fun p => (spatialMollifier (1 / ε) p : ℂ)) := by
    change averagedInverseMode (detectorMollifier (1 / ε)) Z 1 1 = _
    simpa only [zpow_one] using averagedInverseMode_mollifier (1 / ε) cZ.measurable 1 1
  change ContDiff ℝ 2 ψ ∧ (∀ p, ‖ψ p‖ ≤ 1) ∧
    (∃ S ≥ (0 : ℝ), ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) ∧
    (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) ∧ _
  refine ⟨by simpa only [eqn, inv_one, one_smul] using cψ,
    by simpa only [eqn, inv_one, one_smul] using nψ, ⟨S, hS, ?_⟩, ?_, ?_⟩
  · simpa only [eqn, inv_one, one_smul] using bound
  · let Q := P.realCompletion ha ha
    obtain ⟨c, incoming⟩ := P.exists_incoming_gridPhase_of_rate Q hE (2 * τ) s F ext
      (fun d => gridPhaseRate d tile τ) (fun d p hz => by
        change averagedInclination tile (d.physical p) = 0 at hz
        have r := gridPhaseSpeed_mem tile hd ht (d.physical p)
        rw [hz, mul_zero] at r
        exact neg_eq_zero.mpr (le_antisymm r.2 r.1))
    have up (p : Point) (hp : p.1 ≤ c ∨ p.2 ≤ c) : Z ((1 : ℝ)⁻¹ • p) = (1, 1) := by
      simp only [inv_one, one_smul]
      exact Prod.ext (incoming .horizontal p hp) (incoming .vertical p hp)
    refine ⟨c - 1 / ε, fun p hp => ?_⟩
    change averagedInverseMode κ Z 1 1 p = 1
    simpa only [inv_one, one_smul] using averagedInverseMode_incoming zero_lt_one κ support up 1 1 p
      (by simpa only [one_mul] using hp)
  · have pred' : ∀ᵐ v ∂κ, ∀ d : TransportDirection,
        (∫⁻ p in rect a a, ENNReal.ofReal (P.smallAngleDensity (R * ε) p) *
          ‖d.component (P.centerPhase p) - d.component (Z (p + v))‖ₑ) ≤ ENNReal.ofReal (B * W) := by
      filter_upwards [support] with v hv d
      rw [lintegral_square_physical a d]
      cases d with
      | vertical => simpa [TransportDirection.physical, TransportDirection.component, Z,
          gridPredictedPhases] using pred .vertical v hv.1 hv.2
      | horizontal => simpa [TransportDirection.physical, TransportDirection.component, Z,
          gridPredictedPhases] using pred .horizontal v.swap hv.2 hv.1
    have cost := center_cost_le P (fun i => gridCutoff K ε (P.tile i)) (fun i => gridCutoff_mem ..)
      (fun i => gridCutoff_zero hK he _) κ cZ.measurable norms pred'
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at cost
    change _ ≤ 2 * B * W
    exact cost.trans_eq (by ring)

end SquarePacking.WastedSpace

