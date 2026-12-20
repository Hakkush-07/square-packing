module

public import SquarePacking.WastedSpace.GridThreshold.Cells
public import SquarePacking.Fourier.TileModeEstimate
public import SquarePacking.Fourier.RealModeVariation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Cellwise cancellation for the diagonal test

Apply the same cutoff on the same completed board to the positive tests
`1 ± g/2`. The cost of replacing cutoff values on the tiles by a single
value per grid cell depends on the off-slit waste. This comparison applies
to any bounded complex test, including the modulated diagonal character.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace

private theorem integral_shift {f : Point → ℝ} {A : Set Point} (iA : volume A ≠ ⊤)
    (hi : IntegrableOn f A) :
    (∫ z in A, 1 + (1 / 2 : ℝ) * f z) = volume.real A + (1 / 2) * ∫ z in A, f z := by
  rw [integral_add (integrableOn_const iA) (hi.const_mul _), setIntegral_const,
    smul_eq_mul, mul_one, integral_const_mul]

/-- Real part of the cell comparison, with absolute values of the uncancelled cell means. -/
theorem exists_gridCutoff_real_mode_comparison :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ {K ε : ℝ}, AboveInt.slitThresholdConst ≤ K →
      0 < ε → ε ≤ η → ∀ {k n : ℕ} (P : Packing (Fin n) (k + ε) (k + ε)) {f : Point → ℝ},
      Measurable f → (∀ z, |f z| ≤ 1) →
      |(∑ i, gridCutoff K ε (P.tile i) * (∫ z in (P.tile i).closedTile, f z)) -
        ∫ z in rect (k + ε) (k + ε), f z| ≤
        2 * P.waste + D / (K * ε) * AboveInt.nonSlitWaste P ε +
          ∑ i, |∫ z in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, f z| := by
  obtain ⟨D, η, hD, hη, compare⟩ := exists_gridCutoff_test_balance
  refine ⟨D, η, hD, hη, ?_⟩
  intro K ε hK he het k n P
  let a := (k : ℝ) + ε
  let G := integerGrid (k + 1) (k + 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have vol := Packing.volume_rect (b := a) ha
  have rectvol : volume.real (rect a a) = a * a := by
    rw [measureReal_def, vol, ENNReal.toReal_ofReal (mul_nonneg ha ha)]
  have oneSide (f : Point → ℝ) (hm : Measurable f) (bound : ∀ z, |f z| ≤ 1) :
      (∑ i, gridCutoff K ε (P.tile i) * (∫ z in (P.tile i).closedTile, f z)) -
        (∫ z in rect a a, f z) ≤ 2 * P.waste + D / (K * ε) * AboveInt.nonSlitWaste P ε +
          ∑ i, |∫ z in (G.tile i).closedTile, f z| := by
    let H := fun z => 1 + (1 / 2 : ℝ) * f z
    have bounds (z : Point) : 1 / 2 ≤ H z ∧ H z ≤ 3 / 2 := by
      dsimp [H]
      have h := abs_le.mp (bound z)
      constructor <;> linarith [h.1, h.2]
    have intF {A : Set Point} (iA : volume A ≠ ⊤) : IntegrableOn f A :=
      IntegrableOn.of_bound iA.lt_top hm.aestronglyMeasurable 1
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using bound z)
    have it (q : UnitSquare) : (1 - ∫ z in q.closedTile, H z) =
        -(1 / 2 : ℝ) * ∫ z in q.closedTile, f z := by
      rw [show (∫ z in q.closedTile, H z) = _ from integral_shift (by simp) (intF (by simp)),
        measureReal_def, q.volume_closedTile, ENNReal.toReal_one]
      ring
    have cell (i) : (∫ z in (G.tile i).closedTile, |1 - H z|) ≤ 1 / 2 := by
      calc
        _ ≤ ∫ _ in (G.tile i).closedTile, (1 / 2 : ℝ) := by
          apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
            (integrableOn_const (by simp))
          exact ae_of_all _ fun z => abs_le.mpr
            ⟨by linarith [(bounds z).2], by linarith [(bounds z).1]⟩
        _ = _ := by simp [measureReal_def]
    have test := compare hK he het P H (measurable_const.add (measurable_const.mul hm))
      ⟨2, fun z => abs_le.mpr ⟨by linarith [(bounds z).1], by linarith [(bounds z).2]⟩⟩
      (fun z => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (bounds z).1) (fun z _ => (bounds z).1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) cell
    have shift : (∫ z in rect a a, H z) = a * a + (1 / 2) * ∫ z in rect a a, f z :=
      (integral_shift (vol ▸ ENNReal.ofReal_ne_top) (intF (vol ▸ ENNReal.ofReal_ne_top))).trans
        (by rw [rectvol])
    change (n : ℝ) - (∫ z in rect a a, H z) + _ ≤ _ at test
    rw [shift] at test
    simp only [it, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_left_comm _ (-(1 / 2 : ℝ)), ← Finset.mul_sum] at test
    have hw : P.waste = a * a - n := by simp [Packing.waste, a]
    dsimp only [G]
    linarith only [test, hw, (show 0 ≤ AboveInt.nonSlitWaste P ε from ENNReal.toReal_nonneg)]
  intro f hm bound
  apply abs_le.mpr
  refine ⟨?_, oneSide f hm bound⟩
  have neg := oneSide (fun z => -f z) hm.neg (fun z => by simpa using bound z)
  simp only [integral_neg, mul_neg, Finset.sum_neg_distrib, abs_neg] at neg
  linarith only [neg]

/-- A norm-one real functional transfers the comparison to a complex Fourier mode. -/
theorem exists_gridCutoff_mode_comparison :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ {K ε : ℝ}, AboveInt.slitThresholdConst ≤ K →
      0 < ε → ε ≤ η → ∀ {k n : ℕ} (P : Packing (Fin n) (k + ε) (k + ε)) {f : Point → ℂ},
      Continuous f → (∀ z, ‖f z‖ ≤ 1) →
      ‖(∑ i, gridCutoff K ε (P.tile i) • (∫ z in (P.tile i).closedTile, f z)) -
        ∫ z in rect (k + ε) (k + ε), f z‖ ≤
        2 * P.waste + D / (K * ε) * AboveInt.nonSlitWaste P ε +
          ∑ i, ‖∫ z in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, f z‖ := by
  obtain ⟨D, η, hD, hη, compare⟩ := exists_gridCutoff_real_mode_comparison
  refine ⟨D, η, hD, hη, ?_⟩
  intro K ε hK he het k n P f cf bound
  let G := integerGrid (k + 1) (k + 1)
  let R := rect ((k : ℝ) + ε) (k + ε)
  let x := (∑ i, gridCutoff K ε (P.tile i) • (∫ z in (P.tile i).closedTile, f z)) - ∫ z in R, f z
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
  have contract (z : ℂ) : |g z| ≤ ‖z‖ :=
    (g.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hg)
  have red {A : Set Point} (hA : IsCompact A) :
      (∫ z in A, g (f z)) = g (∫ z in A, f z) :=
    g.integral_comp_comm (cf.continuousOn.integrableOn_compact hA)
  have cmp := compare hK he het P (g.continuous.comp cf).measurable
    (fun z => (contract (f z)).trans (bound z))
  change |(∑ i, gridCutoff K ε (P.tile i) * ∫ z in (P.tile i).closedTile, g (f z)) -
    (∫ z in R, g (f z))| ≤ _ + ∑ i, |∫ z in (G.tile i).closedTile, g (f z)| at cmp
  have rR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  simp only [red (UnitSquare.isCompact_closedTile _), red rR] at cmp
  have cell := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    contract (∫ z in (G.tile i).closedTile, f z)
  apply le_trans _ (add_le_add le_rfl cell)
  have eqnorm : g x = ‖x‖ := hx
  change ‖x‖ ≤ _
  rw [← eqnorm]
  dsimp only [x]
  rw [map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact (le_abs_self _).trans cmp

open Fourier
open scoped ENNReal

/-- The diagonal sum with the same tile cutoff as the signed test. Only the
uncut real board contributes an endpoint term. The coefficient of the
off-slit waste divided by the cutoff width is independent of `K`. -/
theorem exists_gridCutoff_diagonal_sum :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ {K ε : ℝ}, AboveInt.slitThresholdConst ≤ K →
      0 < ε → ε ≤ η → ∀ {k n : ℕ}, 1 ≤ k → ∀ (P : Packing (Fin n) (k + ε) (k + ε))
      {ψ : Point → ℂ}, ContDiff ℝ 2 ψ → (∀ p, ‖ψ p‖ ≤ 1) →
      (∃ S : ℝ, 0 ≤ S ∧ ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) →
      (∃ (c : ℝ) (w : ℂ), ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = w) →
      let mixed := fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖
      Integrable mixed →
      ‖∑ i, gridCutoff K ε (P.tile i) • ∫ z in (P.tile i).closedTile, ψ z * planeMode 1 1 z‖ ≤
        1 + 2 * P.waste + D / (K * ε) * AboveInt.nonSlitWaste P ε + 24 * ∫ p, mixed p := by
  obtain ⟨D, η, hD, hη, compare⟩ := exists_gridCutoff_mode_comparison
  refine ⟨D, η, hD, hη, ?_⟩
  intro K ε hK he het k n hk P ψ hs hψ hderiv incoming mixed imixed
  obtain ⟨S, hS, hx⟩ := hderiv
  obtain ⟨c, w, inc⟩ := incoming
  let a := (k : ℝ) + ε
  let G := integerGrid (k + 1) (k + 1)
  let f := fun z => ψ z * planeMode 1 1 z
  have cf : Continuous f := hs.continuous.mul (continuous_planeMode 1 1)
  have b := compare hK he het P cf (fun z => by simpa [f] using hψ z)
  have ha : 1 ≤ a := by
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [a]; linarith
  have zeroGrad (p : Point) : physicalGradient (fun _ => (1 : ℝ)) p = 0 := by
    have fd : fderiv ℝ (fun _ : Point => (1 : ℝ)) p = 0 := (hasFDerivAt_const 1 p).fderiv
    simp only [physicalGradient, fd, zero_apply]
    change Complex.equivRealProdCLM.symm 0 = 0
    exact map_zero _
  have bg := real_background_of_incoming ha ha (m := 1) (n := 1) one_ne_zero one_ne_zero
    (C := fun _ => (1 : ℝ)) contDiff_const hs (fun _ => by norm_num) hψ hS hx inc
    (by simp [zeroGrad])
  have mi : 0 ≤ ∫ p, mixed p := integral_nonneg fun _ => norm_nonneg _
  have conv : (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) =
      ENNReal.ofReal (∫ p, mixed p) := by
    simpa only [mixed, ofReal_norm] using
      (ofReal_integral_eq_lintegral_ofReal imixed (ae_of_all _ (fun _ => norm_nonneg _))).symm
  have board : ‖∫ p in rect a a, f p‖ ≤ 8 * (∫ p, mixed p) + 1 := by
    simp only [Int.cast_one, abs_one, mul_one, div_one, Complex.ofReal_one, one_mul,
      zeroGrad, norm_zero, ENNReal.ofReal_zero, lintegral_zero, mul_zero, add_zero, conv] at bg
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at bg
    simpa only [f, planeMode, Int.cast_one, mul_assoc] using bg
  have cell (i) : ‖∫ p in (G.tile i).closedTile, f p‖ ≤
      16 * ∫ p in (G.tile i).closedTile, mixed p := by
    let q := G.tile i
    have angle : q.inclination = 0 := gridSquare_inclination _
    have tile := tile_mode_error q (m := 1) (n := 1) (M := 1) one_ne_zero one_ne_zero
      (by norm_num) (by norm_num) (by rw [angle]; norm_num) hs hψ
    simp only [angle, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_smul, add_zero, mul_zero, zero_add, Int.cast_one, abs_one, tileDerivativeError,
      zero_mul, mul_one, div_one, integral_const_mul] at tile
    rw [← setIntegral_congr_set q.closedTile_ae_eq_openTile.symm,
      ← setIntegral_congr_set q.closedTile_ae_eq_openTile.symm]
    exact tile
  have hbr : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have empty : volume G.uncovered = 0 := by
    rw [G.volume_uncovered hbr]
    simp [Packing.waste, Nat.cast_add]
  have split := integral_uncovered_eq_sub_tiles G imixed.integrableOn
  rw [setIntegral_measure_zero _ empty] at split
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cell i)
  rw [← Finset.mul_sum, (sub_eq_zero.mp split.symm).symm] at sum
  have whole := setIntegral_le_integral imixed (ae_of_all _ fun _ => norm_nonneg _)
    (s := rect (k + 1 : ℕ) (k + 1 : ℕ))
  have tri := norm_le_norm_sub_add (∑ i, gridCutoff K ε (P.tile i) •
    ∫ p in (P.tile i).closedTile, f p) (∫ p in rect a a, f p)
  dsimp only [G] at sum
  dsimp only [a] at tri board
  linarith only [b, board, sum, whole, tri]

/-- The two errors from a smooth predicted phase on one tile. The first
measures its variation on the tile, the second its disagreement with the
diagonal phase of the tile centre. -/
def diagonalPhaseError (q : UnitSquare) (ψ : Point → ℂ) : ℝ :=
  (∫ z in q.closedTile, tileDerivativeError 1 1 q.inclination ψ z) +
    q.inclination ^ 2 * ‖1 - centerMode q 1 1 * ∫ z in q.closedTile, ψ z‖

private theorem tile_diagonal_response (q : UnitSquare) {ψ : Point → ℂ} (hs : ContDiff ℝ 2 ψ)
    (hψ : ∀ p, ‖ψ p‖ ≤ 1) (small : q.inclination ≤ 1 / 8) :
    q.inclination ^ 2 ≤ -(∫ z in q.closedTile, ψ z * planeMode 1 1 z).re +
      130 * q.inclination ^ 3 + diagonalPhaseError q ψ := by
  let I := ∫ z in q.closedTile, ψ z * planeMode 1 1 z
  let Z := centerMode q 1 1 * ∫ z in q.closedTile, ψ z
  let r := q.inclination ^ 2
  have tile := tile_mode_error q (m := 1) (n := 1) (M := 1) one_ne_zero one_ne_zero
    (by norm_num) (by norm_num) (by linarith) hs hψ
  simp only [setIntegral_congr_set q.closedTile_ae_eq_openTile.symm, Int.cast_one,
    abs_one, mul_one] at tile
  have re := (Complex.re_le_norm (I + r • Z)).trans tile
  have corr := mul_le_mul_of_nonneg_left (Complex.re_le_norm (1 - Z)) (sq_nonneg q.inclination)
  rw [Complex.add_re, Complex.smul_re, smul_eq_mul] at re
  rw [Complex.sub_re, Complex.one_re] at corr
  change r ≤ -I.re + _ + (_ + r * ‖1 - Z‖)
  change r * (1 - Z.re) ≤ r * ‖1 - Z‖ at corr
  linarith only [re, corr]

/-- The remaining analytic cost of a smooth predicted phase. -/
def gridPhaseError {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a) (K ε : ℝ) (ψ : Point → ℂ) : ℝ :=
  24 * (∫ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖) +
    ∑ i, gridCutoff K ε (P.tile i) * diagonalPhaseError (P.tile i) ψ

/-- The diagonal energy bound for any smooth phase. The phase error is the
only term involving the particular choice of phase. -/
theorem exists_gridCutoff_energy_of_phase :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ {K ε : ℝ}, AboveInt.slitThresholdConst ≤ K →
      0 < ε → ε ≤ η → (2 * K + AboveInt.slitThresholdConst) * ε ≤ 1 / 260 →
      ∀ {k n : ℕ}, 1 ≤ k → ∀ (P : Packing (Fin n) (k + ε) (k + ε))
      {ψ : Point → ℂ}, ContDiff ℝ 2 ψ → (∀ p, ‖ψ p‖ ≤ 1) →
      (∃ S : ℝ, 0 ≤ S ∧ ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) →
      (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) →
      Integrable (fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖) →
      cutoffEnergy P (fun i => gridCutoff K ε (P.tile i)) ≤
        2 * (1 + 2 * P.waste + D / (K * ε) * AboveInt.nonSlitWaste P ε +
          gridPhaseError P K ε ψ) := by
  obtain ⟨D, η, hD, hη, mode⟩ := exists_gridCutoff_diagonal_sum
  refine ⟨D, η, hD, hη, ?_⟩
  intro K ε hK he het cut k n hk P ψ hs hψ hder inc int
  let w := fun i => gridCutoff K ε (P.tile i)
  let I := fun i => ∫ z in (P.tile i).closedTile, ψ z * planeMode 1 1 z
  let r := fun i => (P.tile i).inclination ^ 2
  have hKp : 0 < K :=
    (by norm_num [AboveInt.slitThresholdConst] : 0 < AboveInt.slitThresholdConst).trans_le hK
  have each (i) : w i * r i ≤ -(w i * (I i).re) + (1 / 2) * (w i * r i) +
      w i * diagonalPhaseError (P.tile i) ψ := by
    by_cases h : (P.tile i).inclination ≤ (2 * K + AboveInt.slitThresholdConst) * ε
    · have small := h.trans cut
      have tile := mul_le_mul_of_nonneg_left
        (tile_diagonal_response (P.tile i) hs hψ (small.trans (by norm_num)))
        (gridCutoff_mem K ε (P.tile i)).1
      have cubic : 130 * (P.tile i).inclination ≤ 1 / 2 := by linarith
      have loss := mul_le_mul_of_nonneg_right cubic
        (mul_nonneg (gridCutoff_mem K ε (P.tile i)).1 (sq_nonneg (P.tile i).inclination))
      dsimp only [w, r, I]
      nlinarith only [tile, loss]
    · have out : w i = 0 := gridCutoff_zero hKp he _ (lt_of_not_ge h)
      simp [out]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at sum
  have lower : -(∑ i, w i • I i).re ≤ ‖∑ i, w i • I i‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  simp only [Complex.re_sum, Complex.smul_re, smul_eq_mul] at lower
  have upper := mode hK he het hk P hs hψ hder (let ⟨c, h⟩ := inc; ⟨c, 1, h⟩) int
  change ‖∑ i, w i • I i‖ ≤ _ at upper
  change ∑ i, w i * r i ≤ 2 * (_ + (_ + ∑ i, w i * diagonalPhaseError (P.tile i) ψ))
  linarith only [sum, lower, upper]

end SquarePacking.WastedSpace
