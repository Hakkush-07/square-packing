module

public import SquarePacking.Transport.BoundaryFlow
public import SquarePacking.Transport.SectionDefect

/-! # Phase-defective sections inside a real rectangle

Trim one displacement bound from each end of a section. The surviving paths
that reach the remaining interval start on the bottom or left boundary, where
the phase is one. The two trimmed intervals cost at most a constant times the waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

/-- Section bound with a prescribed positive defect threshold 2m. -/
theorem exists_section_bound_at {m : ℝ} (hm : 0 < m) :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ {a b : ℝ} {n : ℕ}
      (P : Packing (Fin n) a b), 0 ≤ a → 0 ≤ b → ∀ (d : TransportDirection) {τ y : ℝ},
      0 < τ → τ ≤ δ → 0 ≤ y →
      volume (Icc 0 (d.width a b) ∩ d.defectiveSection P.pinwheelCompletion y (m + m)) ≤
        ENNReal.ofReal (C * (P.waste / τ + P.smallAngleEnergy (K * τ))) := by
  obtain ⟨K, τ₀, B, hK, h₀, hB, hv, hangle, flow⟩ := exists_edgeAvoiding_flow.{0}
  obtain ⟨A, hA, phase⟩ := exists_trajectory_phase_control.{0}
  obtain ⟨L, hL, disp⟩ := exists_flow_displacement_bound.{0}
  let δ := min τ₀ (min 1 (m / (A * K)))
  have hδ : 0 < δ := lt_min h₀ (lt_min zero_lt_one (by positivity))
  refine ⟨2 * L + B.toReal + (2 * Real.pi * 4 / m), K, δ, by positivity, hK, hδ, ?_⟩
  intro a b n P ha hb d τ y hτ ht hy
  let tile := P.pinwheelCompletion
  let E := P.waste
  let Q := P.smallAngleEnergy (K * τ)
  let w := d.width a b
  let pad := L * E
  let D := d.defectiveSection tile y (m + m)
  let T := Icc pad (w - pad) ∩ D
  have hE : 0 ≤ E := P.waste_nonneg ha hb
  have hQ : 0 ≤ Q := P.smallAngleEnergy_nonneg _
  have hp : 0 ≤ pad := mul_nonneg hL.le hE
  have hd := P.pinwheelCompletion_disjoint ha hb
  have hw := P.volume_pinwheelCompletion_uncovered ha
  have hf := hw ▸ ENNReal.ofReal_ne_top (r := P.waste)
  have ht₀ := ht.trans (min_le_left ..)
  have ht₁ : τ ≤ 1 := ht.trans ((min_le_right ..).trans (min_le_left ..))
  have hKτ := mul_le_mul_of_nonneg_left ht₀ hK.le
  have hcut : K * τ ≤ slopeCutoffAngle := (hKτ.trans hangle).trans
    (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  have err : A * K * τ ^ 2 ≤ m := by
    have h := (le_div_iff₀ (by positivity : 0 < A * K)).mp
      (ht.trans ((min_le_right ..).trans (min_le_right ..)))
    exact (mul_le_mul_of_nonneg_left (by nlinarith : τ ^ 2 ≤ τ) (mul_pos hA hK).le).trans
      (by linarith)
  obtain ⟨t₀, F, H, _, hbad⟩ := flow _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted d τ hτ ht₀
  let G := F.position y '' F.survivingLabels d tile τ
  have hmT : MeasurableSet T :=
    measurableSet_Icc.inter (d.measurableSet_defectiveSection tile hd ..)
  have good : volume (T ∩ G) ≤ ENNReal.ofReal ((2 * Real.pi * 4 / m) * (E + Q)) := by
    apply H.defective_width hd hm hE hQ
      (P.lintegral_phaseDriftDensity_pinwheel ha hb _) hmT
    · exact inter_subset_right
    intro l hl hx
    obtain ⟨⟨hlo, hhi⟩, _⟩ := hx
    have hm := disp _ tile hd _ (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted
      hf d _ _ F l 0 y
    rw [hw, ENNReal.toReal_ofReal hE] at hm
    have hin : F.position 0 l ∈ Icc 0 w := ⟨by linarith [(abs_le.mp hm).2],
      by linarith [(abs_le.mp hm).1]⟩
    have h := (phase H hd hK hτ (by linarith) hcut hl hy).1
    change ‖d.phase tile (F.sectionPath l y) - d.phase tile (F.position 0 l, 0)‖ₑ ≤ _ at h
    rw [d.pinwheel_phase_on_boundary P ha hb hin (Or.inl rfl), gridPhase_zero] at h
    exact h.trans (add_le_add ((min_le_left ..).trans (ENNReal.ofReal_le_ofReal err))
      (mul_le_mul_right (lintegral_mono_set Ioc_subset_Iic_self) _))
  have bad : volume Gᶜ ≤ ENNReal.ofReal (B.toReal * (E / τ)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB,
      ENNReal.ofReal_div_of_pos hτ]
    simpa only [G, ← image_compl_eq (F.bijective y), ← hw, E, mul_div_assoc] using hbad y
  have cover : Icc 0 w ∩ D ⊆ (Icc 0 pad ∪ Icc (w - pad) w) ∪ (Gᶜ ∪ (T ∩ G)) := by
    rintro x ⟨⟨hx, hx'⟩, hxD⟩
    by_cases hl : x ≤ pad
    · exact Or.inl (Or.inl ⟨hx, hl⟩)
    by_cases hr : w - pad ≤ x
    · exact Or.inl (Or.inr ⟨hr, hx'⟩)
    exact Or.inr ((em (x ∈ G)).elim (fun h => Or.inr ⟨⟨⟨(le_of_not_ge hl),
      (le_of_not_ge hr)⟩, hxD⟩, h⟩) Or.inl)
  have edge : volume (Icc 0 pad ∪ Icc (w - pad) w) ≤ ENNReal.ofReal (2 * pad) := by
    apply (measure_union_le ..).trans
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel, ← ENNReal.ofReal_add hp hp,
      two_mul]
  have hdiv : E ≤ E / τ := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hE ht₁)
  refine ((measure_mono cover).trans ((measure_union_le ..).trans
    (add_le_add edge ((measure_union_le ..).trans (add_le_add bad good))))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := le_add_of_nonneg_right (a := E / τ) hQ
  calc
    2 * pad + (B.toReal * (E / τ) + (2 * Real.pi * 4 / m) * (E + Q)) ≤
        2 * L * (E / τ + Q) + (B.toReal * (E / τ + Q) + (2 * Real.pi * 4 / m) * (E / τ + Q)) := by
          dsimp only [pad]; rw [← mul_assoc]; gcongr
          exact hdiv.trans h₁
    _ = _ := by ring

/-- A uniform bound for every section of the packing on the positive side of the
incoming boundary. The defect threshold is one half. -/
theorem exists_real_phaseDefect_section_bound :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ {a b : ℝ} {n : ℕ}
      (P : Packing (Fin n) a b), 0 ≤ a → 0 ≤ b → ∀ (d : TransportDirection) {τ y : ℝ},
      0 < τ → τ ≤ δ → 0 ≤ y →
      volume (Icc 0 (d.width a b) ∩ d.defectiveSection P.pinwheelCompletion y (1 / 2)) ≤
        ENNReal.ofReal (C * (P.waste / τ + P.smallAngleEnergy (K * τ))) := by
  simpa only [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num] using
    exists_section_bound_at (by norm_num : (0 : ℝ) < 1 / 4)

end SquarePacking
