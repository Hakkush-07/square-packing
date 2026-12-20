module

public import SquarePacking.WastedSpace.TiltScales.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the shifted phase estimate over a board section
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open scoped ContDiff

variable {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L)

def discrepancy (a : ℝ) (d : TransportDirection) (p : Point) : ℝ :=
  ‖d.phase P.pinwheelCompletion p - gridPhase (rate a * p.2)‖

theorem discrepancy_meas (hl : 0 ≤ L) (a : ℝ) (d : TransportDirection) :
    Measurable (discrepancy P a d) :=
  ((d.measurable_phase _ (P.pinwheelCompletion_disjoint hl hl)).sub
    (continuous_gridPhase.measurable.comp (measurable_const.mul measurable_snd))).norm

theorem discrepancy_le (a : ℝ) (d : TransportDirection) (p : Point) :
    discrepancy P a d p ≤ 2 := by
  apply (norm_sub_le ..).trans
  simp only [TransportDirection.phase,norm_gridPhase]
  norm_num

private theorem trim {G : Set ℝ} {pad R : ℝ} (hp : 0 ≤ pad) (hr : 0 ≤ R)
    (bad : volume Gᶜ ≤ ENNReal.ofReal R) :
    ∃ U : Set ℝ, Icc 0 L ⊆ U ∪ (Icc pad (L - pad) ∩ G) ∧
      volume U ≤ ENNReal.ofReal (R + 2 * pad) := by
  let U := Gᶜ ∪ (Icc 0 pad ∪ Icc (L-pad) L)
  refine ⟨U,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ G
    · rcases le_total x pad with lo|lo
      · exact Or.inl (Or.inr (Or.inl ⟨hx.1,lo⟩))
      rcases le_total x (L-pad) with hi|hi
      · exact Or.inr ⟨⟨lo,hi⟩,h⟩
      exact Or.inl (Or.inr (Or.inr ⟨hi,hx.2⟩))
    exact Or.inl (Or.inl h)
  · apply (measure_union_le ..).trans
    rw [ENNReal.ofReal_add hr (by positivity)]
    apply add_le_add bad
    apply (measure_union_le ..).trans
    rw [Real.volume_Icc,Real.volume_Icc,sub_zero,sub_sub_cancel,← ENNReal.ofReal_add hp hp,two_mul]

/-- Uniform in the position of the section and in the number of orientations. -/
theorem section_estimate :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 ≤ a → a ≤ η → (∀ i, a ≤ (P.tile i).inclination) →
      (∀ i, (P.tile i).inclination ≤ η) → ∀ d : TransportDirection, ∀ y ∈ Icc (0 : ℝ) L,
      (∫⁻ x in Icc (0 : ℝ) L, ENNReal.ofReal (discrepancy P a d (x,y))) ≤
        ENNReal.ofReal (C * (P.waste + otherEnergy P a)) := by
  obtain ⟨K,u,B,hK,hu,hB,vel,cut,flow⟩ := exists_edgeAvoiding_flow.{0}
  obtain ⟨H,hH,disp⟩ := exists_flow_displacement_bound.{0}
  obtain ⟨V,hV,step⟩ := along_path
  let D := V * (diskArea 10).toReal + 2
  let R := B.toReal / u + 2 * H
  have dr : 2 ≤ D := le_add_of_nonneg_left (by positivity)
  have hd : 0 < D := by linarith
  have hr : 0 < R := by unfold R; positivity
  let C := 2 * R + 2 * Real.pi * (4 * D)
  refine ⟨C,by unfold C; positivity,min (1/1024) (K * u / 2),by positivity,?_⟩
  intro n L a P hL ha le least cap d y hy
  let tile := P.pinwheelCompletion
  let E := P.waste
  let T := otherEnergy P a
  have he : 0 ≤ E := P.waste_nonneg hL hL
  have hT : 0 ≤ T := other_nonneg P a
  have disj := P.pinwheelCompletion_disjoint hL hL
  have hw := P.volume_pinwheelCompletion_uncovered hL
  obtain ⟨s,F,control,_,bad⟩ := flow _ tile disj _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted d u hu le_rfl
  let G := F.position y '' F.survivingLabels d tile u
  let I := Icc (H*E) (L-H*E)
  let J (x : ℝ) := ∫⁻ t in Iic y, density P a V (d.physical (F.sectionPath (F.label (x,y)) t))
  let e (x : ℝ) := ENNReal.ofReal (discrepancy P a d (x,y))
  have mG : MeasurableSet G :=
    (F.sectionEquiv y).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (F.measurableSet_survivingLabels ((d.contDiff_velocity tile disj _).of_le (by simp))
        d tile u)
  have loss : volume Gᶜ ≤ ENNReal.ofReal (B.toReal * E / u) := by
    rw [ENNReal.ofReal_div_of_pos hu, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hB]
    simpa only [G, ← image_compl_eq (F.bijective y), E, ← hw] using bad y
  obtain ⟨U,cover,vol⟩ := trim (L := L) (mul_nonneg hH.le he) (by positivity) loss
  have sides : (∫⁻ x in U, e x) ≤ ENNReal.ofReal (2 * (R * E)) := by
    apply (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
      (discrepancy_le P a d (x,y)))).trans
    rw [setLIntegral_const,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_right
    exact vol.trans_eq (by unfold R; congr 1;ring)
  have mass : (∫⁻ x in G, J x) ≤ ENNReal.ofReal (4 * (D * (E+T))) := by
    have m := density_meas P a V
    apply (control.occupation_surviving disj y m).trans
    apply (mul_le_mul_right (d.lintegral_sections_le _ m y) 4).trans
    rw [density_mass P hL a hV,← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    change 4 * (D * E + 2 * T) ≤ _
    linarith only [mul_le_mul_of_nonneg_right dr hT]
  have point (x) (h : x ∈ I ∩ G) : e x ≤ ENNReal.ofReal (2 * Real.pi) * J x := by
    obtain ⟨hi,l,hl,rfl⟩ := h
    have good (t) (_ : t ∈ Icc (0:ℝ) y) : F.position t l ∈ Icc (0:ℝ) L := by
      have m := disp _ tile disj _ (isCompact_Icc.prod isCompact_Icc)
        P.pinwheelCompletion_tilted (hw.trans_ne ENNReal.ofReal_ne_top) d _ _ F l y t
      rw [hw,ENNReal.toReal_ofReal he] at m
      obtain ⟨lo,up⟩ := abs_le.mp m
      exact ⟨by linarith only [lo,hi.1],by linarith only [up,hi.2]⟩
    simp only [e,discrepancy,ofReal_norm,J,F.label_position]
    exact step P d hL ha (le.trans (min_le_left ..)) least (by positivity) vel cut cap
      F hl y hy good
  have interior : (∫⁻ x in I ∩ G, e x) ≤
      ENNReal.ofReal (2 * Real.pi * (4 * (D * (E+T)))) := by
    apply (setLIntegral_mono' (measurableSet_Icc.inter mG) point).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul_right ((lintegral_mono_set inter_subset_right).trans mass) _
  apply (lintegral_mono_set cover).trans ((lintegral_union_le ..).trans
    ((add_le_add sides interior).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ C * (E+T)
  unfold C
  linarith only [mul_nonneg hr.le hT]

end SquarePacking.WastedSpace.TiltScales
