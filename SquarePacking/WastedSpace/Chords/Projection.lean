module

public import SquarePacking.WastedSpace.Chords.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Waste and inclination budgets for sheared sections

Use x as the parameter and y - tx as the transverse label. The Jacobian
is one. Integrating the derivative of the regularized inclination along
each line gives a majorant for every tile meeting that line.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

variable {n : ℕ} {L : ℝ}

theorem holes_measurable (P : Packing (Fin n) L L) : MeasurableSet (holes P) :=
  (measurableSet_Icc.prod measurableSet_Icc).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isOpen_openTile.measurableSet)

theorem slice_budget {U : Set Point} (h : MeasurableSet U) (fin : volume U ≠ ⊤)
    (sub : U ⊆ rect L L) (t : ℝ) :
    Measurable (fun y => volume.real (cut U t y)) ∧
    Integrable (fun y => volume.real (cut U t y)) ∧
    (∫ y, volume.real (cut U t y)) = volume.real U := by
  have hm := h.preimage (continuous_shear t).measurable
  have he : (∫⁻ y, volume (cut U t y)) = volume U := by
    rw [← (shear_preserving t).measure_preimage h.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    rfl
  have hi : Measurable (fun y => volume (cut U t y)) := measurable_measure_prodMk_right hm
  refine ⟨hi.ennreal_toReal,integrable_toReal_of_lintegral_ne_top hi.aemeasurable
    (he.trans_ne fin),?_⟩
  have hs (y) : volume (cut U t y) ≠ ⊤ :=
    ((measure_mono (show cut U t y ⊆ Icc 0 L from fun _ hx => (sub hx).1)).trans_lt
      measure_Icc_lt_top).ne
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ =>
    measureReal_nonneg) hi.ennreal_toReal.aestronglyMeasurable]
  simp only [measureReal_def, ENNReal.ofReal_toReal (hs _), he]

theorem gap_budget (P : Packing (Fin n) L L) (hL : 0 ≤ L) (t : ℝ) :
    Measurable (gap P t) ∧ Integrable (gap P t) ∧ (∫ y, gap P t y) = P.waste := by
  have sub : holes P ⊆ rect L L := sdiff_subset
  have fin : volume (rect L L) ≠ ⊤ := by rw [Packing.volume_rect hL]; finiteness
  obtain ⟨hm,hi,eq⟩ := slice_budget (holes_measurable P)
    ((measure_mono sub).trans_lt fin.lt_top).ne sub t
  refine ⟨hm,hi,eq.trans ?_⟩
  have hsub := iUnion_subset fun i => (P.tile i).openTile_subset_closedTile.trans (P.contained i)
  rw [holes,measureReal_sdiff hsub
    (MeasurableSet.iUnion fun i => (P.tile i).isOpen_openTile.measurableSet) fin]
  simp [measureReal_def, Packing.volume_rect hL, ENNReal.toReal_ofReal (mul_nonneg hL hL),
    measure_iUnion P.disjoint (fun i => (P.tile i).isOpen_openTile.measurableSet),
    tsum_fintype, Packing.waste]

private theorem line_majorant {g : Point → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hi : Integrable fun p => ‖physicalGradient g p‖) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ H : ℝ → ℝ, Measurable H ∧ Integrable H ∧ (∀ y, 0 ≤ H y) ∧
      (∀ x y, g (shear t (x, y)) ≤ H y) ∧
      (∫ y, H y) ≤ 2 * ∫ p, ‖physicalGradient g p‖ := by
  let D (p : Point) := |fderiv ℝ g (shear t p) (1,t)|
  have cd : Continuous D := (((hg.continuous_fderiv one_ne_zero).comp
    (continuous_shear t)).clm_apply continuous_const).abs
  let G (p : Point) := ‖physicalGradient g p‖
  have bd (p : Point) : D p ≤ 2 * G (shear t p) := by
    let z := shear t p
    have v : (1,t) = (1,0) + t • ((0,1) : Point) := by ext <;> simp
    have x : |fderiv ℝ g z (1,0)| ≤ G z := Complex.abs_re_le_norm (physicalGradient g z)
    have y : |fderiv ℝ g z (0,1)| ≤ G z := Complex.abs_im_le_norm (physicalGradient g z)
    unfold D
    rw [v, map_add,map_smul, smul_eq_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact (add_le_add x ((mul_le_of_le_one_left (abs_nonneg _) ht).trans y)).trans_eq
      (two_mul _).symm
  have is := (shear_preserving t).integrable_comp_of_integrable hi
  have idp : Integrable D (volume.prod volume) := (is.const_mul 2).mono'
    cd.aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      (Real.norm_of_nonneg (abs_nonneg _)).le.trans (bd p))
  refine ⟨fun y => ∫ x, D (x, y), cd.stronglyMeasurable.integral_prod_left'.measurable,
    idp.integral_prod_right,
    fun _ => integral_nonneg fun _ => abs_nonneg _,?_,?_⟩
  · intro x y
    let s (u : ℝ) := shear t (u,y)
    let f := g ∘ s
    have hf : ContDiff ℝ 1 f := hg.comp (by unfold s shear; fun_prop)
    have compact : HasCompactSupport f := by
      refine exists_compact_iff_hasCompactSupport.mp
        ⟨Prod.fst '' tsupport g,hc.isCompact.image continuous_fst,?_⟩
      intro u hu
      by_contra hn
      exact hu ⟨s u,subset_closure (show s u ∈ Function.support g from hn),rfl⟩
    have he (u : ℝ) : |deriv f u| = D (u,y) := by
      have ds : HasDerivAt s (1,t) u := by
        have d : HasDerivAt (fun x : ℝ => t*x + y) t u := by
          simpa only [mul_one] using (((hasDerivAt_id' u).const_mul t).add_const y)
        exact (hasDerivAt_id' u).prodMk d
      exact congrArg abs (((hg.differentiable_one (s u)).hasFDerivAt).comp_hasDerivAt u ds).deriv
    change f x ≤ ∫ u, D (u,y)
    simp_rw [← he]
    rw [← compact.integral_Iic_deriv_eq hf x]
    have hit : Integrable (deriv f) :=
      (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport compact.deriv
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hit.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)))
  · rw [← integral_prod_symm D idp]
    refine (integral_mono idp (is.const_mul 2) bd).trans_eq ?_
    rw [integral_const_mul]
    exact congrArg (fun x : ℝ => 2*x) ((shear_preserving t).integral_comp
      ((continuous_shear t).measurableEmbedding (shear_injective t)) G)


/-- A single bound works for all inclinations of the slicing direction
between -π/4 and π/4. -/
theorem exists_projection :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ t : ℝ, |t| ≤ 1 → ∃ H : ℝ → ℝ, Measurable H ∧ Integrable H ∧ (∀ y, 0 ≤ H y) ∧
        (∀ i y, (cut (P.tile i).openTile t y).Nonempty → (P.tile i).inclination ≤ H y) ∧
        (∫ y, H y) ≤ C * P.waste := by
  obtain ⟨c,_,hc,_,base⟩ := exists_averagedInclination_bounds.{0}
  obtain ⟨A,hA,budget⟩ := exists_integral_orientationGradient_bound.{0}
  refine ⟨2*A/c,by positivity,?_⟩
  intro L n P hL t ht
  let Q := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hw := P.volume_pinwheelCompletion_uncovered hL
  obtain ⟨hi,_,bound⟩ := budget _ Q hd (hw.trans_ne ENNReal.ofReal_ne_top)
  have compact := (hasCompactSupport_orientationFields Q hd
    (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted).1
  obtain ⟨H,mH,iH,pos,line,cost⟩ := line_majorant
    ((contDiff_averagedInclination Q hd).of_le (by simp)) compact hi ht
  refine ⟨fun y => H y / c,mH.div_const _,iH.div_const _,fun y => div_nonneg (pos y) hc.le,?_,?_⟩
  · rintro i y ⟨x,hx⟩
    have a := (base _ Q hd (Sum.inl i) _ ((P.tile i).openTile_subset_closedTile hx)).1
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (a.trans (line x y)))
  · rw [integral_div]
    change _ ≤ A * (volume (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ).toReal at bound
    rw [hw, ENNReal.toReal_ofReal (P.waste_nonneg hL hL)] at bound
    have b := (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans bound
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (cost.trans
      ((mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
        (mul_assoc _ _ _).symm)) hc.le

end SquarePacking.WastedSpace.Chords
