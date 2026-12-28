module

public import SquarePacking.WastedSpace.SharpWaste.UnitProfile
public import SquarePacking.WastedSpace.SharpWaste.ProfileDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common unit constant on scaled and physical sections

The vertical application uses the middle transverse interval to take
traces. The horizontal application needs a bound throughout the square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {F : Point → ℂ} {M e : ℝ} {B : ℝ → ℝ}

theorem VariationBound.scaled_unit_test (h : VariationBound F (3 * M / e) B)
    (hm : 0 < M) (he : 0 < e) (mf : Measurable F) (hf : ∀ p, ‖F p‖ = 1) :
    let G := scaledPhase F e
    let E := e * ∫ x in spanI (3 * M / e), B x
    ∃ a c, DiagonalTest (3 * M) 1 a ∧ ‖c‖ = 1 ∧
      profileDistance G M c ≤ 4 * ‖profileTest a G (3 * M)‖ + E ∧
      e ^ 2 * (∫ p in box 0 (3 * M / e), ‖F p - c‖) ≤
        6 * M * (4 * ‖profileTest a G (3 * M)‖ + 2 * E) := by
  intro G E
  let R := 3 * M / e
  have hr : 0 < R := by unfold R; positivity
  have hs := h.scale he (by positivity)
  have mg : Measurable G := measurable_scaledPhase mf e
  have hg (p) : ‖G p‖ = 1 := hf _
  obtain ⟨a, c, ha, hc, cost⟩ := hs.exists_unit_test (by positivity) mg hg
  rw [integral_span_div B he (by positivity), smul_eq_mul] at cost
  refine ⟨a, c, ha, hc, ?_, ?_⟩
  · have sub : spanI (2 * M) ⊆ spanI (3 * M) := Icc_subset_Icc (by linarith) (by linarith)
    have gi : IntegrableOn (fun x => ‖lineProfile G (3 * M) x - c‖) (spanI (3 * M)) :=
      ((integrableOn_unit_span _ (measurable_lineProfile mg _)
        (norm_lineProfile_le (by positivity) hg)).sub
          (integrableOn_const measure_Icc_lt_top.ne)).norm
    exact (setIntegral_mono_set gi (ae_of_all _ fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall sub)).trans cost
  · have back : (∫ x in spanI (3 * M), ‖lineProfile G (3 * M) x - c‖) =
        e * ∫ x in spanI R, ‖lineProfile F R x - c‖ := by
      simp only [G, lineProfile_scaled F he (by positivity : 0 ≤ 3 * M)]
      exact integral_span_div (fun x => ‖lineProfile F R x - c‖) he (by positivity)
    have area := h.area_unit hr mf hf c
    apply (mul_le_mul_of_nonneg_left area (sq_nonneg e)).trans
    let D := ∫ x in spanI R, ‖lineProfile F R x - c‖
    have d : e * D ≤ 4 * ‖profileTest a G (3 * M)‖ + E := back.ge.trans cost
    calc
      _ = 6 * M * (E + e * D) := by
        unfold E D R
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [d]) (by positivity)

end SquarePacking.WastedSpace.SharpWaste
