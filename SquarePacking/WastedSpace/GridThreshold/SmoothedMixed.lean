module

public import SquarePacking.WastedSpace.GridThreshold.SmoothedCenters

/-! # The mixed derivative of the smoothed grid phase

Splitting the mixed derivative of the product into two divergences leaves
only products of first derivatives of different lifts. The transport
equations express the product of their two forward derivatives using the
common rate and the product of their transverse derivatives.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

open Fourier

/-- The inverse circular phase of a real lift. -/
def inversePhase (A : Point → ℝ) (p : Point) : ℂ :=
  Complex.exp (((-(2 * Real.pi : ℝ) : ℂ) * Complex.I) * (A p : ℂ))

private theorem inversePhase_eq (A : Point → ℝ) (p : Point) :
    inversePhase A p = (gridPhase (A p))⁻¹ := by
  rw [gridPhase, Circle.coe_exp, ← Complex.exp_neg]
  unfold inversePhase
  congr 1
  push_cast
  ring

private theorem inversePhase_norm (A : Point → ℝ) (p : Point) : ‖inversePhase A p‖ = 1 := by
  simp only [inversePhase_eq, norm_inv, norm_gridPhase, inv_one]

private theorem inversePhase_smooth {A : Point → ℝ} (ca : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (inversePhase A) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ca)).cexp

private theorem inversePhase_derivative {A : Point → ℝ} (ha : Differentiable ℝ A) (v p : Point) :
    ‖directional v (inversePhase A) p‖ = 2 * Real.pi * |fderiv ℝ A p v| := by
  let c := ((-(2 * Real.pi : ℝ) : ℂ) * Complex.I)
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp p (ha p).hasFDerivAt).const_mul c).cexp).fderiv
  have eqn : directional v (inversePhase A) p = inversePhase A p * (c * (fderiv ℝ A p v : ℂ)) :=
    congrArg (fun L : Point →L[ℝ] ℂ => L v) h
  rw [eqn, norm_mul, inversePhase_norm, one_mul, norm_mul]
  simp [c, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem directional_mul (v p : Point) {u w : Point → ℂ}
    (hu : Differentiable ℝ u) (hw : Differentiable ℝ w) :
    directional v (fun z => u z * w z) p =
      directional v u p * w p + u p * directional v w p := by
  simp [directional, fderiv_fun_mul (hu p) (hw p), mul_comm, add_comm]

private theorem split_mixed_product {u v : Point → ℂ} (cu : ContDiff ℝ ∞ u)
    (cv : ContDiff ℝ ∞ v) (x y : Point) (p : Point) :
    directional y (directional x (fun z => u z * v z)) p =
      (directional y u p * directional x v p - directional x u p * directional y v p) +
        directional x (fun z => u z * directional y v z) p +
        directional y (fun z => directional x u z * v z) p := by
  have du := cu.differentiable (by simp)
  have dv := cv.differentiable (by simp)
  have dU (w : Point) : Differentiable ℝ (directional w u) :=
    ((cu.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable_one
  have dV (w : Point) : Differentiable ℝ (directional w v) :=
    ((cv.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable_one
  simp_rw [funext (fun p => directional_mul x p du dv)]
  have diff₁ : DifferentiableAt ℝ (fun z => directional x u z * v z) p := ((dU x).mul dv) p
  have diff₂ : DifferentiableAt ℝ (fun z => u z * directional x v z) p := (du.mul (dV x)) p
  rw [directional, fderiv_fun_add diff₁ diff₂]
  change directional y (fun z => directional x u z * v z) p +
    directional y (fun z => u z * directional x v z) p = _
  rw [directional_mul y p du (dV x), directional_mul x p du (dV y),
    directional_comm y x (cv.of_le (by simp)) p]
  ring

private theorem forward_product_le {ax ay bx by' r f ε : ℝ}
    (ha : ax + f * ay = r) (hb : by' - f * bx = r)
    (hr : |r| ≤ ε) (hf : |f| ≤ 1) :
    |ax| * |by'| ≤ ε * (|ax| + |by'| + |r|) + |ay| * |bx| := by
  have id : ax * by' = r * ax + r * by' - r * r - f * f * ay * bx := by
    linear_combination (by' - r) * ha - f * ay * hb
  rw [← abs_mul, id]
  apply (abs_sub ..).trans
  calc
    _ ≤ ((|r * ax| + |r * by'|) + |r * r|) + |f * f * ay * bx| :=
      add_le_add ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl
    _ ≤ _ := by
      simp only [abs_mul]
      have hff : |f| * |f| ≤ 1 := (mul_le_mul hf hf (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h₁ := mul_le_mul_of_nonneg_right hr (abs_nonneg ax)
      have h₂ := mul_le_mul_of_nonneg_right hr (abs_nonneg by')
      have h₃ := mul_le_mul_of_nonneg_right hr (abs_nonneg r)
      have h₄ := mul_le_mul_of_nonneg_right hff (mul_nonneg (abs_nonneg ay) (abs_nonneg bx))
      linarith only [h₁, h₂, h₃, h₄]

private theorem mixed_smoothing_le {A B r : Point → ℝ} (cA : ContDiff ℝ ∞ A)
    (cB : ContDiff ℝ ∞ B) (mr : Measurable r) (x y : Point)
    {ε : ℝ} (he : 0 ≤ ε) {M T Q H : ℝ≥0∞}
    (ownA : (∫⁻ p, ENNReal.ofReal |fderiv ℝ A p x|) ≤ M)
    (ownB : (∫⁻ p, ENNReal.ofReal |fderiv ℝ B p y|) ≤ M)
    (transverse : (∫⁻ p, ENNReal.ofReal |fderiv ℝ A p y| * ENNReal.ofReal |fderiv ℝ B p x|) ≤ T)
    (rate : (∫⁻ p, ENNReal.ofReal |r p|) ≤ Q)
    (prod : ∀ p, |fderiv ℝ A p x| * |fderiv ℝ B p y| ≤
      ε * (|fderiv ℝ A p x| + |fderiv ℝ B p y| + |r p|) + |fderiv ℝ A p y| * |fderiv ℝ B p x|)
    {k : Point → ℂ} (ck : ContDiff ℝ 1 k) (sk : HasCompactSupport k)
    (mass : (∫⁻ p, ‖k p‖ₑ) ≤ 1) (kx : (∫⁻ p, ‖directional x k p‖ₑ) ≤ H)
    (ky : (∫⁻ p, ‖directional y k p‖ₑ) ≤ H) :
    let u := fun p => inversePhase A p * inversePhase B p
    let c := ENNReal.ofReal (2 * Real.pi)
    (∫⁻ p, ‖directional y (directional x (spatialConvolution u k)) p‖ₑ) ≤
      c ^ 2 * (T + (ENNReal.ofReal ε * (M + M + Q) + T)) + c * M * H + c * M * H := by
  intro u c
  let U := inversePhase A
  let V := inversePhase B
  let D (a : Point → ℝ) (v p : Point) := ENNReal.ofReal |fderiv ℝ a p v|
  have mD {a : Point → ℝ} (hs : ContDiff ℝ ∞ a) (v : Point) : Measurable (D a v) :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).abs.measurable.ennreal_ofReal
  have du {a : Point → ℝ} (hs : ContDiff ℝ ∞ a) (v p : Point) :
      ‖directional v (inversePhase a) p‖ₑ = c * D a v p := by
    rw [← ofReal_norm, inversePhase_derivative (hs.differentiable (by simp)),
      ENNReal.ofReal_mul (by positivity)]
  have unit (a : Point → ℝ) (p : Point) : ‖inversePhase a p‖ₑ = 1 := by
    rw [← ofReal_norm, inversePhase_norm, ENNReal.ofReal_one]
  have cU := inversePhase_smooth cA
  have cV := inversePhase_smooth cB
  have cd {a : Point → ℂ} (hs : ContDiff ℝ ∞ a) (v : Point) : ContDiff ℝ 1 (directional v a) :=
    (hs.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  let L := fun p => directional y U p * directional x V p - directional x U p * directional y V p
  let Dx := fun p => U p * directional y V p
  let Dy := fun p => directional x U p * V p
  have cL : Continuous L := (((cd cU y).mul (cd cV x)).sub ((cd cU x).mul (cd cV y))).continuous
  have cx : ContDiff ℝ 1 Dx := (cU.of_le (by simp)).mul (cd cV y)
  have cy : ContDiff ℝ 1 Dy := (cd cU x).mul (cV.of_le (by simp))
  have forward : (∫⁻ p, D A x p * D B y p) ≤ ENNReal.ofReal ε * (M + M + Q) + T := by
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal ε * (D A x p + D B y p + ENNReal.ofReal |r p|) +
          D A y p * D B x p := by
        apply lintegral_mono fun p => ?_
        simpa (disch := positivity) only [D, ENNReal.ofReal_add, ENNReal.ofReal_mul]
          using ENNReal.ofReal_le_ofReal (prod p)
      _ ≤ _ := by
        rw [lintegral_add_left (f := fun p => ENNReal.ofReal ε *
            (D A x p + D B y p + ENNReal.ofReal |r p|))
            (measurable_const.mul (((mD cA x).add (mD cB y)).add
              (continuous_abs.measurable.comp mr).ennreal_ofReal)),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (f := fun p => D A x p + D B y p) ((mD cA x).add (mD cB y)),
          lintegral_add_left (mD cA x)]
        exact add_le_add (mul_le_mul_right (add_le_add (add_le_add ownA ownB) rate) _) transverse
  have remBound : (∫⁻ p, ‖L p‖ₑ) ≤ c ^ 2 * (T + (ENNReal.ofReal ε * (M + M + Q) + T)) := by
    calc
      _ ≤ ∫⁻ p, c ^ 2 * (D A y p * D B x p + D A x p * D B y p) := by
        apply lintegral_mono fun p => (eNorm_sub_le ..).trans ?_
        simp only [U, V, eNorm_mul, du cA, du cB]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [lintegral_const_mul (f := fun p => D A y p * D B x p + D A x p * D B y p) _
            (((mD cA y).mul (mD cB x)).add ((mD cA x).mul (mD cB y))),
          lintegral_add_left (f := fun p => D A y p * D B x p) ((mD cA y).mul (mD cB x))]
        exact mul_le_mul_right (add_le_add transverse forward) _
  have mx : (∫⁻ p, ‖Dx p‖ₑ) ≤ c * M := by
    simp only [Dx, U, V, eNorm_mul, unit, one_mul, du cB]
    rw [lintegral_const_mul _ (mD cB y)]
    exact mul_le_mul_right ownB _
  have my : (∫⁻ p, ‖Dy p‖ₑ) ≤ c * M := by
    simp only [Dy, U, V, eNorm_mul, unit, mul_one, du cA]
    rw [lintegral_const_mul _ (mD cA x)]
    exact mul_le_mul_right ownA _
  apply (convolution_mixed_mass_le x y ((cU.mul cV).of_le (by simp)) cL cx cy ck sk
    (split_mixed_product cU cV x y)).trans
  exact add_le_add (add_le_add ((mul_le_mul' remBound mass).trans_eq (mul_one _))
    (mul_le_mul' mx kx)) (mul_le_mul' my ky)

/-- A transport lift in the physical coordinates of the packing. -/
def gridPhysicalLift {ι : Type*} (tile : ι → UnitSquare) (τ : ℝ) {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d))
    (d : TransportDirection) (p : Point) : ℝ :=
  (F d).predictedLift (gridPhaseRate d tile τ) (d.physical.symm p)

theorem gridPhysicalLift_smooth {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ)
    {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d))
    (d : TransportDirection) : ContDiff ℝ ∞ (gridPhysicalLift tile τ F d) :=
  ((F d).contDiff_predictedLift (d.contDiff_velocity tile hd _)
    (contDiff_gridPhaseRate d tile hd ht)).comp d.physical.symm.toContinuousLinearEquiv.contDiff

theorem gridPhysicalLift_directional {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ)
    {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d))
    (d : TransportDirection) (p v : Point) :
    fderiv ℝ (gridPhysicalLift tile τ F d) p v =
      fderiv ℝ ((F d).predictedLift (gridPhaseRate d tile τ)) (d.physical.symm p)
        (d.physical.symm v) := by
  have cu := (F d).contDiff_predictedLift (d.contDiff_velocity tile hd _)
    (contDiff_gridPhaseRate d tile hd ht)
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v)
    (((cu.differentiable (by simp) _).hasFDerivAt.comp p
      d.physical.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv)

/-- The diagonal mode on the two physical lifts before smoothing. -/
def gridInverseMode {ι : Type*} (tile : ι → UnitSquare) (τ : ℝ) {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d))
    (p : Point) : ℂ :=
  inversePhase (gridPhysicalLift tile τ F .horizontal) p *
    inversePhase (gridPhysicalLift tile τ F .vertical) p

theorem gridInverseMode_smooth {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ)
    {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d)) :
    ContDiff ℝ ∞ (gridInverseMode tile τ F) :=
  (inversePhase_smooth (gridPhysicalLift_smooth tile hd ht F .horizontal)).mul
    (inversePhase_smooth (gridPhysicalLift_smooth tile hd ht F .vertical))

theorem gridInverseMode_derivative_le {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ)
    {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d)) (v p : Point) :
    ‖directional v (gridInverseMode tile τ F) p‖ ≤
      2 * Real.pi * |fderiv ℝ (gridPhysicalLift tile τ F .horizontal) p v| +
      2 * Real.pi * |fderiv ℝ (gridPhysicalLift tile τ F .vertical) p v| := by
  have ca (d : TransportDirection) := gridPhysicalLift_smooth tile hd ht F d
  unfold gridInverseMode
  rw [directional_mul v p
    ((inversePhase_smooth (ca .horizontal)).differentiable (by simp))
    ((inversePhase_smooth (ca .vertical)).differentiable (by simp))]
  apply (norm_add_le ..).trans_eq
  simp only [norm_mul, inversePhase_norm, mul_one, one_mul,
    inversePhase_derivative ((ca _).differentiable (by simp))]

theorem gridSmoothedPhase_eq_convolution {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) (ε : ℝ)
    {s : TransportDirection → ℝ}
    (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * Real.sqrt ε)) (s d)) :
    gridSmoothedPhase tile ε F = spatialConvolution (gridInverseMode tile (Real.sqrt ε) F)
      (fun p => (spatialMollifier (1 / ε) p : ℂ)) := by
  have continuousLift (d : TransportDirection) :=
    (gridPhysicalLift_smooth tile hd (Real.sqrt_nonneg ε) F d).continuous
  have cZ : Continuous (gridPredictedPhases tile (Real.sqrt ε) F) :=
    (continuous_gridPhase.comp (continuousLift .horizontal)).prodMk
      (continuous_gridPhase.comp (continuousLift .vertical))
  rw [gridSmoothedPhase, averagedInverseMode_mollifier _ cZ.measurable]
  congr 1
  funext p
  simp only [gridInverseMode, gridPredictedPhases, gridPhysicalLift, inversePhase_eq, zpow_one,
    mul_inv, TransportDirection.physical]
  rfl

/-- The off-slit uncovered area is bounded by the full waste. -/
theorem nonSlitWaste_le_waste {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a) (ha : 0 ≤ a) (ε : ℝ) :
    AboveInt.nonSlitWaste P ε ≤ P.waste := by
  have finite : volume P.uncovered ≠ ⊤ := P.volume_uncovered ha ▸ ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono finite (measure_mono (sdiff_subset (t := AboveInt.slitSet ε)
    (s := P.uncovered)))
  simpa only [AboveInt.nonSlitWaste, Measure.real_def, P.volume_uncovered ha,
    ENNReal.toReal_ofReal (P.waste_nonneg ha ha)] using h

/-- The mixed derivative of the prescribed, smoothed diagonal mode has
integral at most a constant times the slit width times the square of the waste. -/
theorem exists_gridSmoothedPhase_mixed_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) →
          TransverseFlow (d.velocity P.pinwheelCompletion (2 * Real.sqrt ε)) (s d)),
        let ψ := gridSmoothedPhase P.pinwheelCompletion ε F
        let mixed := fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖
        Integrable mixed ∧ (∫ p, mixed p) ≤ C * ε * P.waste ^ 2 := by
  obtain ⟨B, η, hB, hη, lift⟩ := exists_gridPhaseLift_derivative_bounds
  obtain ⟨A₀, hA₀, angular⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨K, hK, kernel⟩ := mollifier_norms
  let c := 2 * Real.pi
  let C := c ^ 2 * (8 * B ^ 2 + 6 * B + A₀) + 6 * c * B * K + 1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, min η (1 / 256), by dsimp [C]; positivity, lt_min hη (by norm_num), ?_⟩
  intro n a ε ha he hes P s F ψ mixed
  let E := P.waste
  let τ := Real.sqrt ε
  let Y := AboveInt.nonSlitWaste P ε
  let D := ε * E + τ * Y
  let tile := P.pinwheelCompletion
  let A := gridPhysicalLift tile τ F .horizontal
  let B' := gridPhysicalLift tile τ F .vertical
  let q := gridPhaseSpeed tile τ
  let r := fun p => -q p
  let f := transportSlope tile (2 * τ)
  let k := fun p => (spatialMollifier (1 / ε) p : ℂ)
  let x : Point := (1, 0)
  let y : Point := (0, 1)
  have ht : 0 < τ := Real.sqrt_pos.mpr he
  have sq : τ ^ 2 = ε := Real.sq_sqrt he.le
  have small : τ ≤ 1 / 16 := by nlinarith [hes.trans (min_le_right ..)]
  have ht₁ : τ ≤ 1 := by linarith
  have het : ε ≤ τ := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have hE := P.waste_nonneg ha ha
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have yE : Y ≤ E := nonSlitWaste_le_waste P ha ε
  have hD : 0 ≤ D := add_nonneg (mul_nonneg he.le hE) (mul_nonneg ht.le hY)
  have dB : D ≤ 2 * τ * E := by
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_right het hE, mul_le_mul_of_nonneg_left yE ht.le]
  have dE : D ≤ 2 * E := dB.trans (by nlinarith only [mul_le_mul_of_nonneg_right ht₁ hE])
  have hd := P.pinwheelCompletion_disjoint ha ha
  have cA := gridPhysicalLift_smooth tile hd ht.le F .horizontal
  have cB := gridPhysicalLift_smooth tile hd ht.le F .vertical
  have cq := contDiff_gridPhaseSpeed tile hd ht.le
  have ca (d : TransportDirection) := gridPhysicalLift_directional tile hd ht.le F d
  obtain ⟨_, own, cross⟩ := lift ha he (hes.trans (min_le_left ..)) P s F
  let u (d : TransportDirection) := (F d).predictedLift (gridPhaseRate d tile τ)
  have aD (v p : Point) : fderiv ℝ A p v = fderiv ℝ (u .horizontal) p.swap v.swap :=
    ca .horizontal p v
  have bD (v p : Point) : fderiv ℝ B' p v = fderiv ℝ (u .vertical) p v := ca .vertical p v
  have M : B * (E ^ 2 + E * D) ≤ 3 * B * E ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dE hE) hB.le]
  have ownA : (∫⁻ p, ENNReal.ofReal |fderiv ℝ A p x|) ≤ ENNReal.ofReal (3 * B * E ^ 2) := by
    simp_rw [aD]
    rw [show (∫⁻ p : Point, ENNReal.ofReal |fderiv ℝ (u .horizontal) p.swap x.swap|) =
        ∫⁻ p, ENNReal.ofReal |fderiv ℝ (u .horizontal) p x.swap| from
      TransportDirection.horizontal.lintegral_physical
        (fun p => ENNReal.ofReal |fderiv ℝ (u .horizontal) p x.swap|)]
    exact (own .horizontal).trans (ENNReal.ofReal_le_ofReal M)
  have ownB : (∫⁻ p, ENNReal.ofReal |fderiv ℝ B' p y|) ≤ ENNReal.ofReal (3 * B * E ^ 2) := by
    simp_rw [bD]
    exact (own .vertical).trans (ENNReal.ofReal_le_ofReal M)
  have trans : (∫⁻ p, ENNReal.ofReal |fderiv ℝ A p y| * ENNReal.ofReal |fderiv ℝ B' p x|) ≤
      ENNReal.ofReal (4 * B ^ 2 * ε * E ^ 2) := by
    simp_rw [aD, bD, mul_comm (ENNReal.ofReal |fderiv ℝ (u .horizontal) _ _|)]
    apply cross.trans (ENNReal.ofReal_le_ofReal _)
    have m := pow_le_pow_left₀ (mul_nonneg hB.le hD) (mul_le_mul_of_nonneg_left dB hB.le) 2
    nlinarith only [m, congrArg (fun t => 4 * B ^ 2 * t * E ^ 2) sq]
  have rate : (∫⁻ p, ENNReal.ofReal |r p|) ≤ ENNReal.ofReal (A₀ * E ^ 2) := by
    obtain ⟨kq, qmass⟩ := gridPhaseSpeed_mass_le P ha ht.le
    have qpos (p : Point) : 0 ≤ q p := (gridPhaseSpeed_mem tile hd ht.le p).1
    simp only [r, abs_neg, abs_of_nonneg (qpos _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (cq.continuous.integrable_of_hasCompactSupport kq)
      (ae_of_all _ qpos)]
    exact ENNReal.ofReal_le_ofReal (qmass.trans (angular _ P ha ha))
  have prod (p : Point) : |fderiv ℝ A p x| * |fderiv ℝ B' p y| ≤
      ε * (|fderiv ℝ A p x| + |fderiv ℝ B' p y| + |r p|) +
        |fderiv ℝ A p y| * |fderiv ℝ B' p x| := by
    have equation (d : TransportDirection) (z : Point) := ((F d).predictedLift_partials
      ((d.contDiff_velocity tile hd _).of_le (by simp))
      ((contDiff_gridPhaseRate d tile hd ht.le).of_le (by simp)) z).2
    apply forward_product_le (f := f p)
    · simpa [aD, x, y, u, f, r, q, tile, τ, transverseDerivative,
        gridPhaseRate, TransportDirection.physical] using equation .horizontal p.swap
    · have v := equation .vertical p
      simpa [bD, x, y, u, f, r, q, tile, τ, sub_eq_add_neg, transverseDerivative,
        gridPhaseRate, TransportDirection.physical] using v
    · exact (abs_neg (q p)).le.trans ((abs_gridPhaseSpeed_le tile hd ht.le p).trans_eq sq)
    · exact (abs_smoothSaturation_le (by positivity : 0 < 2 * τ) _).trans (by linarith)
  have hh := one_div_pos.mpr he
  obtain ⟨mass, kx, ky⟩ := kernel hh
  have ck : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp (contDiff_spatialMollifier _)
  have sk : HasCompactSupport k := (compact_spatialMollifier hh).comp_left
    (g := Complex.ofReal) (by simp)
  have raw := mixed_smoothing_le cA cB cq.continuous.neg.measurable x y he.le ownA ownB trans
    rate prod (ck.of_le (by simp)) sk mass kx ky
  have eqn : ψ = spatialConvolution (fun p => inversePhase A p * inversePhase B' p) k :=
    gridSmoothedPhase_eq_convolution tile hd ε F
  have raw' : (∫⁻ p, ENNReal.ofReal (mixed p)) ≤ ENNReal.ofReal (C * ε * E ^ 2) := by
    change (∫⁻ p, ENNReal.ofReal ‖directional y (directional x ψ) p‖) ≤ _
    simp_rw [eqn, ofReal_norm]
    apply raw.trans
    rw [show K / (1 / ε) = K * ε by simp [div_eq_mul_inv]]
    simp (disch := positivity) only [← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_add]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C, c]
    nlinarith only [mul_nonneg he.le (sq_nonneg E)]
  have cp : ContDiff ℝ 2 ψ := by
    rw [eqn]
    apply sk.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      ((inversePhase_smooth cA).mul (inversePhase_smooth cB)).continuous.locallyIntegrable
    exact ck.of_le (by simp)
  have cm : Continuous mixed :=
    (((cp.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const (c := x))
      ).continuous_fderiv one_ne_zero |>.clm_apply (continuous_const (y := y))).norm
  have hm (p : Point) : 0 ≤ mixed p := norm_nonneg _
  have hi : Integrable mixed := by
    refine ⟨cm.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_eNorm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hm _)]
      using raw'.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hm)] at raw'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp raw'

end SquarePacking.WastedSpace
