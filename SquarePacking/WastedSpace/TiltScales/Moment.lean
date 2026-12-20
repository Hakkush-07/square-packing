module

public import SquarePacking.WastedSpace.TiltScales.Coherence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal moment at the least inclination

At frequency sec a the tiles of inclination a contribute with a common
sign, up to the integrated phase error. The remaining tiles can cancel
at most a constant times their own angular energy.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open Chords Fourier

variable {n : ℕ} {L a : ℝ}

private theorem mean_le {θ : ℝ} (ha : 0 ≤ a) (le : a ≤ |θ|) (sm : |θ| ≤ 1 / 1024) :
    ‖modeMean ((Real.cos θ + Real.sin θ) / Real.cos a)‖ ≤ 8 * |θ| := by
  let u := (Real.cos θ + Real.sin θ) / Real.cos a
  have ca := small_cos (show |a| ≤ 1 / 1024 by rw [abs_of_nonneg ha]; exact le.trans sm)
  have cp : 0 < Real.cos a := by linarith
  have diff : |Real.cos θ - Real.cos a| ≤ |θ| := by
    rw [abs_le]
    constructor <;> nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ),
      Real.one_sub_sq_div_two_le_cos (x := a),Real.cos_le_one a,Real.cos_le_one θ,sq_abs θ]
  have err : |u - 1| ≤ 4 * |θ| := by
    dsimp [u]
    rw [div_sub_one cp.ne',abs_div,abs_of_pos cp,div_le_iff₀ cp]
    obtain ⟨s,t⟩ := abs_le.mp (Real.abs_sin_le_abs (x := θ))
    obtain ⟨d,e⟩ := abs_le.mp diff
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left ca (abs_nonneg θ)]
  have low : 1 / 2 ≤ u := by linarith [(abs_le.mp err).1]
  have up : 0 < u := by linarith
  have sin : |Real.sin (Real.pi * u)| ≤ Real.pi * |u - 1| := by
    have z := Real.abs_sin_le_abs (x := Real.pi * (u - 1))
    rw [abs_mul,abs_of_pos Real.pi_pos,mul_sub,mul_one,Real.sin_sub,Real.sin_pi,
      Real.cos_pi] at z
    simpa using z
  change ‖modeMean u‖ ≤ _
  rw [modeMean_eq_sinc,Complex.norm_real,Real.norm_eq_abs,
    Real.sinc_of_ne_zero (by positivity),abs_div,abs_of_pos (mul_pos Real.pi_pos up),
    div_le_iff₀ (mul_pos Real.pi_pos up)]
  linarith only [sin,mul_le_mul_of_nonneg_left err Real.pi_pos.le,
    mul_le_mul_of_nonneg_left low (show 0 ≤ Real.pi * |θ| by positivity)]

private def moment (a : ℝ) (q : UnitSquare) : ℂ :=
  ∫ p in q.openTile, wave (Real.cos a) p

private theorem moment_le (q : UnitSquare) (ha : 0 ≤ a) (le : a ≤ q.inclination)
    (sm : q.inclination ≤ 1 / 1024) :
    ‖moment a q‖ ≤ 64 * q.inclination ^ 2 := by
  let θ := q.signedAngle
  let Q : UnitSquare := ⟨q.center,θ⟩
  let u (t : ℝ) := (Real.cos t + Real.sin t) / Real.cos a
  have al : aligned q θ := q.orientation_signedAngle.symm
  have eq (x y : ℝ) : wave (Real.cos a) (Q.verticalLine x y) =
      wave (Real.cos a) q.center * mode (u θ) x * mode (u (-θ)) y := by
    simp only [wave,mode,← gridPhase_add,Q,UnitSquare.verticalLine,u,Real.cos_neg,Real.sin_neg]
    congr 1
    ring
  rw [moment,aligned_open al,integral_openTile_frame Q (continuous_wave _)]
  unfold squareAverage unitAverage
  simp_rw [eq,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_const_mul]
  change ‖wave (Real.cos a) q.center * modeMean (u θ) * modeMean (u (-θ))‖ ≤ _
  rw [norm_mul,norm_mul,wave,norm_gridPhase,one_mul]
  have b (t : ℝ) (h : |t| = q.inclination) : ‖modeMean (u t)‖ ≤ 8 * q.inclination := by
    rw [← h]
    exact mean_le ha (le.trans_eq h.symm) (h.le.trans sm)
  have e : |θ| = q.inclination := q.abs_signedAngle
  apply (mul_le_mul (b θ e) (b (-θ) ((abs_neg θ).trans e)) (norm_nonneg _)
    (mul_nonneg (by norm_num) q.inclination_nonneg)).trans_eq
  ring

private theorem least_moment (q : UnitSquare) (eq : q.inclination = a)
    (sm : q.inclination ≤ 1 / 1024) :
    a ^ 2 / 4 + (moment a q).re ≤
      64 * a ^ 2 * ‖wave (Real.cos a) q.center - 1‖ := by
  have hθ := q.abs_signedAngle.le.trans sm
  have hc : 0 < Real.cos q.signedAngle := by linarith [small_cos hθ]
  let R := response (Real.tan q.signedAngle)
  let z := wave (Real.cos a) q.center
  have lo : a ^ 2 / 4 ≤ R := by
    rw [← eq,← q.abs_signedAngle,sq_abs]
    exact response_bound hθ
  have rp : 0 ≤ R := (by positivity : 0 ≤ a ^ 2 / 4).trans lo
  have mz : moment a q = -(R : ℂ) * z := by
    have h := tile_wave (q := q) q.orientation_signedAngle.symm hc
    rw [← Real.cos_abs,q.abs_signedAngle,eq] at h
    exact h
  have hi : R ≤ 64 * a ^ 2 := by
    have h := moment_le q (q.inclination_nonneg.trans eq.le) eq.ge sm
    rwa [mz,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp,
      show ‖z‖ = 1 from norm_gridPhase _,mul_one,eq] at h
  have diff : 1 - z.re ≤ ‖z-1‖ := by
    simpa only [Complex.sub_re,Complex.one_re,norm_sub_rev (1 : ℂ) z] using
      Complex.re_le_norm (1-z)
  rw [mz,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,Complex.ofReal_re]
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  linarith only [lo,mul_le_mul_of_nonneg_left diff rp]

private theorem pointwise (P : Packing (Fin n) L L) (hl : 0 ≤ L) (ha : 0 ≤ a)
    (i : Fin n) (le : a ≤ (P.tile i).inclination) (sm : (P.tile i).inclination ≤ 1 / 16384)
    (p : Point) (m : p ∈ (P.tile i).openTile) :
    (P.tile i).inclination ^ 2 / 8 + (moment a (P.tile i)).re - 65 * rest a (P.tile i) ≤
      64 * a ^ 2 * error P a p := by
  have h : (P.tile i).inclination ≤ 1 / 1024 := by linarith
  by_cases eq : (P.tile i).inclination = a
  · have z := (least_moment _ eq h).trans (mul_le_mul_of_nonneg_left
      (centre_error P hl m ha le h) (by positivity))
    rw [eq] at z sm
    rw [rest,ite_eq_left eq,eq]
    linarith only [z,mul_le_mul_of_nonneg_right sm (sq_nonneg a)]
  · have z := (Complex.re_le_norm _).trans (moment_le _ ha le h)
    rw [rest,ite_eq_right eq]
    linarith only [z,sq_nonneg (P.tile i).inclination,
      mul_nonneg (sq_nonneg a) (error_nn P a p)]

private theorem integrated (P : Packing (Fin n) L L) (hl : 0 ≤ L) (ha : 0 ≤ a)
    (least : ∀ i, a ≤ (P.tile i).inclination) (sm : ∀ i, (P.tile i).inclination ≤ 1 / 16384) :
    P.angularEnergy / 8 + (∑ i, moment a (P.tile i)).re - 65 * otherEnergy P a ≤
      64 * a ^ 2 * ∫ p in rect L L, error P a p := by
  have sub (i) := (P.tile i).openTile_subset_closedTile.trans (P.contained i)
  have all : (⋃ i ∈ Finset.univ, (P.tile i).openTile) ⊆ rect L L :=
    iUnion₂_subset fun i _ => sub i
  have ig : IntegrableOn (fun p => 64 * a ^ 2 * error P a p) (rect L L) :=
    (error_integrable P hl a).const_mul (64 * a ^ 2)
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_mono_set ig (ae_of_all _ fun p =>
    mul_nonneg (by positivity) (error_nn P a p)) (ae_of_all _ fun _ => @all _))
  rw [integral_biUnion_finset Finset.univ (fun i _ => (P.tile i).isOpen_openTile.measurableSet)
    (fun _ _ _ _ h => P.disjoint h) (fun i _ => ig.mono_set (sub i)),
    Packing.angularEnergy,otherEnergy,Complex.re_sum,Finset.sum_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have b := setIntegral_mono_on (integrableOn_const (by simp)) (ig.mono_set (sub i))
    (P.tile i).isOpen_openTile.measurableSet (pointwise P hl ha i (least i) (sm i))
  simpa [setIntegral_const,measureReal_def] using b

/-- With a² L bounded, the energy at the least inclination a is controlled
by the uncovered area and the energy of the other inclinations. -/
theorem energy_away {M : ℝ} (hm : 0 ≤ M) :
    ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L),
      1 ≤ L → 0 ≤ a → a ≤ η → (∀ i, a ≤ (P.tile i).inclination) →
      (∀ i, (P.tile i).inclination ≤ η) → a ^ 2 * L ≤ M →
      P.angularEnergy ≤ B * (1 + P.waste + otherEnergy P a) := by
  obtain ⟨K,hK,waveBound⟩ := exists_wave_bound
  obtain ⟨C,hC,η,hη,err⟩ := error_bound
  refine ⟨8*(66 + K + 64*C*M),by positivity,min η (1/16384),by positivity,?_⟩
  intro n L a P hl ha as least cap am
  have hL := zero_le_one.trans hl
  have he := P.waste_nonneg hL hL
  have ho := other_nonneg P a
  have hc : 0 < Real.cos a := by
    have small := (le_min_iff.mp as).2
    linarith [small_cos (show |a| ≤ 1 / 1024 by rw [abs_of_nonneg ha]; linarith)]
  have full (i) : saturationBump ((P.tile i).inclination / (1 / 2)) = 1 := by
    apply saturationBump.one_of_mem_closedBall
    change dist _ 0 ≤ 1
    rw [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg (P.tile i).inclination_nonneg
      (by norm_num)),div_le_one (by norm_num)]
    linarith [(le_min_iff.mp (cap i)).2]
  have w := waveBound P hl zero_lt_one le_rfl hc (Real.cos_le_one a)
  simp only [full,one_smul,div_one] at w
  let z := ∑ i, moment a (P.tile i)
  have low : -z.re ≤ 1 + K * P.waste :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans w)
  have total := integrated P hL ha least (fun i => (le_min_iff.mp (cap i)).2)
  have e := err P hL ha (le_min_iff.mp as).1 least (fun i => (le_min_iff.mp (cap i)).1)
  have cost : 64 * a ^ 2 * (∫ p in rect L L, error P a p) ≤
      64*C*M * (P.waste + otherEnergy P a) := by
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 64 * a ^ 2)).trans
    linarith only [mul_le_mul_of_nonneg_left am
      (show 0 ≤ 64*C*(P.waste + otherEnergy P a) by positivity)]
  dsimp only [z] at low
  linarith only [total,low,cost,he,ho,hK,mul_nonneg hK.le ho,
    show 0 ≤ C*M by positivity]

/-- The boundary discrepancy forces energy away from the least tilt.
No bound on the number of distinct orientations is needed here. -/
theorem defect_away {M : ℝ} (hm : 0 ≤ M) :
    ∃ J > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L),
      1 ≤ L → 0 ≤ a → a ≤ η → (∀ i, a ≤ (P.tile i).inclination) →
      (∀ i, (P.tile i).inclination ≤ η) → a ^ 2 * L ≤ M →
      L * integerDistance L ≤ J * (1 + P.waste + otherEnergy P a) := by
  obtain ⟨A,hA,η,hη,energy⟩ := energy_away hm
  obtain ⟨C,K,u,hC,_,hu,cost⟩ := exists_boundaryPhaseCost
  refine ⟨C * (2/u + 1 + A),by positivity,η,hη,?_⟩
  intro n L a P hl ha small least cap am
  have lp := zero_lt_one.trans_le hl
  have he := P.waste_nonneg lp.le lp.le
  have ho := other_nonneg P a
  obtain ⟨lo,hi⟩ := boundaryPhaseDefect_bounds L
  have d : integerDistance L ≤ boundaryPhaseDefect L := by
    linarith [show 0 ≤ integerDistance L from abs_nonneg _]
  have e := (P.smallAngleEnergy_le (K*u)).trans (energy P hl ha small least cap am)
  apply (mul_le_mul_of_nonneg_left d lp.le).trans
  apply (cost lp lp P u hu le_rfl).1.trans
  calc
    _ ≤ C * (2 * P.waste / u + P.waste + A * (1 + P.waste + otherEnergy P a)) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc C,show 2 * P.waste / u = 2/u * P.waste by ring]
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith only [show 0 ≤ (2/u + 1) * (1 + otherEnergy P a) by positivity]

end SquarePacking.WastedSpace.TiltScales
