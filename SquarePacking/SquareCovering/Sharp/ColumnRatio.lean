module

public import SquarePacking.SquareCovering.Sharp.RatioBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area to column transfer for both increments with the same discarded heights -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem ratio_area (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L e δ τ u : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < e → e ≤ 1 →
      0 < δ → δ ≤ Real.pi / 8 → 0 < τ → τ ≤ 1 → |u| ≤ 1 / e →
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (C * (n - L ^ 2 : ℝ) / (τ * e ^ 2)) ∧
        ∀ z ∈ box 0 L, z ∉ S → verticalFlat (complete t L) e α z →
        ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 → ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e) →
        shiftResidual (horizontalCharacter (complete t L)) u (average t L (signedCap δ)) z ≤
          τ + 2 * Real.pi * T ^ 2 * e := by
  obtain ⟨K, hk, control⟩ := mass_control
  obtain ⟨η, hη, tol⟩ := tolerance ha
  let b := (diskArea 12).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  let D := centerCost K α η
  let C := ratioFactor α * weight K
  have hc : 0 < C := mul_pos (ratioFactor_pos _) (weight_pos hk.le)
  have hd : 0 ≤ D := mul_nonneg (by positivity)
    (mul_nonneg (weight_pos hk.le).le ENNReal.toReal_nonneg)
  refine ⟨D + C * 1001 ^ 2 * b + 1, by positivity, ?_⟩
  intro n t L e δ τ u c hl opt he he' hp hs ht ht' hu
  have hw : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have h := control hl c
  obtain ⟨S, ms, size, keep⟩ := good_centers c hl hk.le h he he' ha hη
  obtain ⟨iw, mass⟩ := density_integral c hl 12
  let G := average t L (signedCap δ)
  have cv : Continuous (Real.sin ∘ G) :=
    Real.continuous_sin.comp (average_regular t L (abs_signedCap_le hp.le)).continuous
  obtain ⟨g, ig, ng, total, matchg⟩ := box_cover_bound (continuous_density ..).measurable iw
    (fun _ => ENNReal.toReal_nonneg) (measurable_shift (complete t L) cv u)
    (fun _ => norm_nonneg _) (integrable_shift _ cv u) L (by positivity : 0 < 1 / e)
    (by positivity : 0 ≤ 1000 / e) (by positivity : 0 ≤ C / e ^ 2)
  rw [mass] at total
  obtain ⟨U, mu, cost, good⟩ := discard_large_cost (ig.div_const τ)
    (fun p => div_nonneg (ng p) ht.le)
  refine ⟨S ∪ U, ms.union mu, (measure_union_le _ _).trans ((add_le_add size cost).trans ?_), ?_⟩
  · change ENNReal.ofReal (D * _ / _) + _ ≤ _
    rw [integral_div, ← ENNReal.ofReal_add (by positivity)
      (div_nonneg (integral_nonneg ng) ht.le)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw) (by positivity))
    rw [add_mul, add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_of_le_one_left (sq_nonneg _) ht')
    rw [div_le_iff₀ ht]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * (1 / e)) ^ 2)
    apply total.trans_eq
    unfold b
    field_simp
    ring
  intro z hz out flat T room band
  have bound := ratio_band (keep z (fun q => out (Or.inl q))) tol c hl opt hk.le h
    he he' ha ha' hp hs flat room band hu
  rw [boxError_eq, ← mul_assoc] at bound
  have point := (div_le_one ht).mp (good z (fun q => out (Or.inr q)))
  rw [matchg z hz (by
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact bound)] at point
  have hG : |G z| ≤ T * e := (Complex.abs_re_le_norm (vector t L δ z)).trans band.2
  have small : |G z| < Real.pi / 2 := by linarith [mul_pos ha he, Real.pi_pos]
  apply (shiftResidual_change (H := horizontalCharacter (complete t L))
    (fun _ => norm_axialPhase ..) u G (Real.sin ∘ G) z).trans
  refine add_le_add point ?_
  rw [Function.comp_apply, abs_sub_comm]
  calc
    _ ≤ 2 * Real.pi * (1 / e) * (T * e) ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        ((sine_correction small).trans (pow_le_pow_left₀ (abs_nonneg _) hG 2))
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- Quantitative (2.3) at scale e, on vertically flat boxes. The discarded width
times the height allowance is bounded uniformly in the tilt cutoff and shift. -/
theorem column_ratio (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L e δ τ u H : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < e → e ≤ 1 →
      0 < δ → δ ≤ Real.pi / 8 → 0 < τ → τ ≤ 1 → |u| ≤ 1 / e → 0 < H →
      ∃ U : Set ℝ, MeasurableSet U ∧
        volume U * ENNReal.ofReal H ≤ ENNReal.ofReal (C * (n - L ^ 2 : ℝ) / (τ * e ^ 2)) ∧
        ∀ x ∉ U, ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal H ∧
          ∀ y ∉ V, (x, y) ∈ box 0 L → verticalFlat (complete t L) e α (x, y) →
          ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 →
          ‖vector t L δ (x, y)‖ ∈ Icc (3 * α * e) (T * e) →
          ∀ s ∈ ({u, -u} : Set ℝ),
          shiftResidual (horizontalCharacter (complete t L)) s (average t L (signedCap δ)) (x, y) ≤
            τ + 2 * Real.pi * T ^ 2 * e := by
  obtain ⟨C, hc, bound⟩ := ratio_area ha ha'
  refine ⟨2 * C, by positivity, ?_⟩
  intro n t L e δ τ u H c hl opt he he' hp hs ht ht' hu _
  obtain ⟨S, ms, bs, plus⟩ := bound c hl opt he he' hp hs ht ht' hu
  obtain ⟨T, mt, bt, minus⟩ := bound c hl opt he he' hp hs ht ht' ((abs_neg u).trans_le hu)
  obtain ⟨U, mu, cost, good⟩ := discard_tall_sections (ms.union mt) H
  refine ⟨U, mu, cost.trans ((measure_union_le S T).trans ?_), ?_⟩
  · have hw : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
    apply (add_le_add bs bt).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro x hx
  refine ⟨_, (ms.union mt).preimage measurable_prodMk_left, good x hx, ?_⟩
  intro y hy mem flat K room band s hmem
  rcases mem_insert_iff.mp hmem with rfl | hneg
  · exact plus _ mem (fun q => hy (Or.inl q)) flat room band
  · rw [mem_singleton_iff.mp hneg]
    exact minus _ mem (fun q => hy (Or.inr q)) flat room band


end SquarePacking.SquareCovering.Sharp
