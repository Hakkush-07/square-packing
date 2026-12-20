module

public import SquarePacking.WastedSpace.GridThreshold.PhaseDerivatives
public import SquarePacking.WastedSpace.GridThreshold.Energy
import SquarePacking.Geometry.OrientationGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth cutoff for the retained tiles

Average the same weights as in the signed tile inequality. Inside a kernel,
slit stability controls their oscillation. This pays for the derivative,
the error on a tile and the cost of moving the cutoff inside the speed average.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TiltScales

/-- Moving a nonnegative multiplier inside the averaging kernel. -/
private theorem gate_speed {ι : Type} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {τ : ℝ} (ht : 0 ≤ τ) (small : τ ^ 2 ≤ 1) (w : UnitSquare → ℝ)
    (hw : ∀ q, w q ∈ Icc 0 1) (p : Point) {c e : ℝ} (he : 0 ≤ e)
    (near : ∀ i, (disk p 4 ∩ (tile i).closedTile).Nonempty → |c - w (tile i)| ≤ e) :
    c * gridPhaseSpeed tile τ p ≤
      averagedTileField tile (fun i => w (tile i) * cappedSecant τ (tile i).inclination) p + e := by
  let f := fun i => cappedSecant τ (tile i).inclination
  let g := fun i => w (tile i) * f i
  have pos (i) : 0 ≤ f i := (cappedSecant_bounds _ ht).1
  have bf (i) : |f i| ≤ 1 := by
    rw [abs_of_nonneg (pos i)]
    exact (cappedSecant_bounds _ ht).2.trans small
  have bg (i) : |g i| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (hw _).1 (pos _))]
    exact (mul_le_of_le_one_left (pos i) (hw _).2).trans ((le_abs_self _).trans (bf i))
  have cmp : (c-e) * gridPhaseSpeed tile τ p ≤ averagedTileField tile g p := by
    rw [gridPhaseSpeed,averagedTileField_eq,averagedTileField_eq,← integral_const_mul]
    apply integral_mono ((integrable_kernel_mul_tileField tile hd f zero_le_one bf p).const_mul _)
      (integrable_kernel_mul_tileField tile hd g zero_le_one bg p)
    intro x
    by_cases hx : orientationKernel (p-x) = 0
    · simp [hx]
    dsimp only
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (orientationKernel_nonneg _)
    by_cases h : ∃ i, x ∈ (tile i).openTile
    · obtain ⟨i,hi⟩ := h
      have m := support_orientationKernel_sub p (show x ∈ Function.support
        (fun z => orientationKernel (p-z)) from hx)
      have mem : x ∈ disk p 4 := Metric.ball_subset_ball (by norm_num : (3:ℝ) ≤ 4) m
      have a := (abs_le.mp (near i ⟨x,mem,(tile i).openTile_subset_closedTile hi⟩)).2
      rw [tileField_of_mem _ hd _ hi,tileField_of_mem _ hd _ hi]
      exact mul_le_mul_of_nonneg_right (show c-e ≤ w (tile i) by linarith only [a]) (pos i)
    · simp [tileField_of_outside tile _ (not_exists.mp h)]
  have b := (le_abs_self _).trans ((abs_gridPhaseSpeed_le tile hd ht p).trans small)
  change _ ≤ averagedTileField tile g p + e
  linarith only [cmp,mul_le_of_le_one_right he b]

/-- The error and gradient have a common integrable majorant. The weighted
speed costs only the retained angular energy plus the same error. -/
theorem cutoff_gate :
    ∃ C > (0:ℝ), ∃ η > (0:ℝ), ∀ {n : ℕ} {L K r : ℝ},
      0 ≤ L → 0 < K → 0 < r → r ≤ η → ∀ (P : Packing (Fin n) L L),
      let w := fun i => gridCutoff K r (P.tile i)
      let Z := C * (P.waste + AboveInt.nonSlitWaste P r / (K*r))
      ∃ χ e : Point → ℝ, ContDiff ℝ 1 χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧
        Measurable e ∧ (∀ z, 0 ≤ e z) ∧ (∫⁻ z, ENNReal.ofReal (e z)) ≤ ENNReal.ofReal Z ∧
        (∀ z, ‖fderiv ℝ χ z‖ ≤ e z) ∧
        (∀ i z, z ∈ (P.tile i).openTile → |χ z - w i| ≤ e z) ∧
        (∫⁻ z, ENNReal.ofReal (χ z * gridPhaseSpeed P.pinwheelCompletion (Real.sqrt r) z)) ≤
          ENNReal.ofReal (cutoffEnergy P w + Z) := by
  obtain ⟨η,D,hη,hD,stab⟩ := AboveInt.exists_slit_orientation_stability.{0}
  obtain ⟨M,hm⟩ := (hasCompactSupport_orientationKernel.fderiv ℝ).exists_bound_of_continuous
    (contDiff_orientationKernel.continuous_fderiv (by simp))
  let A := ∫ x, ‖fderiv ℝ orientationKernel x‖
  have ha : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hm₀ : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have oh := orientationKernelHeight_pos
  let B := (A+1)*D + M + orientationKernelHeight
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B * ((diskArea 10).toReal + 1),by positivity,min η 1,lt_min hη one_pos,?_⟩
  intro n L K r hl hK hr small P w Z
  have kr := mul_pos hK hr
  let tile := P.pinwheelCompletion
  let u := fun i => gridCutoff K r (tile i)
  let U := (⋃ i, (tile i).closedTile)ᶜ
  let V := U \ AboveInt.slitSet r
  let a := fun (S : Set Point) p => (localWaste S 10 p).toReal
  let e := fun z => B * (a U z + a V z / (K*r))
  let χ := averagedTileField tile u
  let τ := Real.sqrt r
  have ht : 0 ≤ τ := Real.sqrt_nonneg _
  have nn (i) : 0 ≤ u i := (gridCutoff_mem ..).1
  have bd (i) : |u i| ≤ 1 := by rw [abs_of_nonneg (nn i)]; exact (gridCutoff_mem ..).2
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cc : ContDiff ℝ 1 χ :=
    (contDiff_averagedTileField tile hd u zero_le_one bd).of_le (by simp)
  have en (z) : 0 ≤ e z := by unfold e a; positivity
  have mem (z) : χ z ∈ Icc 0 1 := by
    have le : |χ z| ≤ 1 := by
      simpa using averagedTileField_error_le tile hd u zero_le_one bd z (v := 0)
        zero_le_one (fun i _ => by simpa using bd i)
    refine ⟨?_,(le_abs_self _).trans le⟩
    unfold χ
    rw [averagedTileField_eq]
    exact integral_nonneg fun x => mul_nonneg (orientationKernel_nonneg _) (tsum_nonneg fun i =>
      indicator_nonneg (fun _ _ => nn i) x)
  obtain ⟨iu,iv,mu,mv⟩ := local_slit_masses P hl r
  have ie : Integrable e := (iu.add (iv.div_const (K*r))).const_mul B
  have mass : (∫ z, e z) ≤ Z := by
    unfold e
    rw [integral_const_mul,integral_add iu (iv.div_const _),integral_div,mu]
    have v := div_le_div_of_nonneg_right mv kr.le
    have y : 0 ≤ AboveInt.nonSlitWaste P r := ENNReal.toReal_nonneg
    unfold Z
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [mul_div_assoc] at v
    linarith only [v,P.waste_nonneg hl hl,div_nonneg y kr.le]
  have osc (z i j) (hi : (disk z 4 ∩ (tile i).closedTile).Nonempty)
      (hj : (disk z 4 ∩ (tile j).closedTile).Nonempty) :
      |u i - u j| ≤ D * (a V z / (K*r)) := by
    rw [show u i-u j = (1-u j)-(1-u i) by ring]
    exact (complementary_oscillation kr _ _).trans
      ((div_le_div_of_nonneg_right (stab _ tile hd hr.le (small.trans (min_le_left ..))
        z j i hj hi) kr.le).trans_eq (by rw [mul_div_assoc]))
  have near (z i) (hi : (disk z 4 ∩ (tile i).closedTile).Nonempty) :
      |χ z - u i| ≤ e z := by
    have x : 0 ≤ a U z := ENNReal.toReal_nonneg
    have y : 0 ≤ a V z / (K*r) := div_nonneg ENNReal.toReal_nonneg kr.le
    apply (averagedTileField_error_le tile hd u zero_le_one bd z (by positivity)
      (fun j hj => osc z j i hj hi)).trans
    have l : D ≤ B := by unfold B; nlinarith
    have m : orientationKernelHeight * |u i| ≤ B :=
      (mul_le_of_le_one_right oh.le (bd i)).trans (by unfold B; nlinarith)
    unfold e
    rw [mul_add,add_comm (B * _)]
    exact add_le_add (mul_le_mul_of_nonneg_right l y) (mul_le_mul_of_nonneg_right m x)
  have me (S : Set Point) : Measurable (a S) := (measurable_localWaste S 10).ennreal_toReal
  refine ⟨χ,e,cc,mem,measurable_const.mul ((me U).add ((me V).div_const _)),en,
    ?_,?_,fun i z hz => near z (Sum.inl i)
    ⟨z,Metric.mem_ball_self (by norm_num),(P.tile i).openTile_subset_closedTile hz⟩,?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal ie (ae_of_all _ en)]
    exact ENNReal.ofReal_le_ofReal mass
  · intro z
    have x : 0 ≤ a U z := ENNReal.toReal_nonneg
    have y : 0 ≤ a V z / (K*r) := div_nonneg ENNReal.toReal_nonneg kr.le
    apply (norm_fderiv_averagedTileField_le tile hd u zero_le_one bd z (by positivity)
      (osc z) hm₀ hm).trans
    have l : A * D ≤ B := by unfold B; nlinarith
    have m : M * 1 ≤ B := by unfold B; nlinarith
    unfold e
    rw [mul_add,add_comm (B * _),← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right l y) (mul_le_mul_of_nonneg_right m x)
  · let W := fun q : UnitSquare => gridCutoff K r q * cappedSecant τ q.inclination
    obtain ⟨ig,mg⟩ := averaged_completion_mass P hl W
      (fun q h => by simp [W,cappedSecant,h,min_eq_left ht])
    have g (i) : W (P.tile i) ≤ w i * (P.tile i).inclination ^ 2 := by
      let t := (P.tile i).inclination
      have p : 0 ≤ min t τ := le_min (P.tile i).inclination_nonneg ht
      exact mul_le_mul_of_nonneg_left ((AboveInt.inv_cos_sub_one_le_sq p
        ((min_le_left ..).trans (P.tile i).inclination_le)).trans
        (pow_le_pow_left₀ p (min_le_left ..) 2)) (gridCutoff_mem ..).1
    have dom (z) := gate_speed tile hd ht (by
      rw [show τ ^ 2 = r from Real.sq_sqrt hr.le]; exact small.trans (min_le_right ..))
      (gridCutoff K r) (gridCutoff_mem K r) z (en z) (near z)
    have pos (z) := mul_nonneg (mem z).1 (gridPhaseSpeed_mem tile hd ht z).1
    apply (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (dom z))).trans
    change (∫⁻ z, ENNReal.ofReal
      ((averagedTileField P.pinwheelCompletion (W ∘ P.pinwheelCompletion) + e) z)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (ig.add ie)
      (ae_of_all _ fun z => (pos z).trans (dom z)), integral_add' ig ie, mg]
    exact ENNReal.ofReal_le_ofReal (add_le_add (Finset.sum_le_sum fun i _ => g i) mass)

end SquarePacking.WastedSpace.TiltScales
