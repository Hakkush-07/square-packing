module

public import SquarePacking.WastedSpace.SharpWaste.ThreeShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Identifying the slope of a phase on a section

Both fits may have arbitrary constant phase. Only the slope difference
is subject to a size constraint at the test increment.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def sectionPhase (c : ℂ) (s x : ℝ) := c * gridPhase (x * s)

theorem norm_sectionPhase (c : ℂ) (s x : ℝ) : ‖sectionPhase c s x‖ = ‖c‖ := by
  rw [sectionPhase, norm_mul, norm_gridPhase, mul_one]

theorem continuous_sectionPhase (c : ℂ) (s : ℝ) : Continuous (sectionPhase c s) :=
  continuous_const.mul (continuous_gridPhase.comp (continuous_id'.mul continuous_const))

theorem section_difference {c : ℂ} (hc : ‖c‖ = 1) (b : ℂ) (s t y : ℝ) :
    ‖sectionPhase c s y - sectionPhase b t y‖ =
      ‖gridPhase (y * (s - t)) - b / c‖ := by
  have ne : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hc.symm)
  have eq : sectionPhase c s y - sectionPhase b t y =
      (gridPhase (y * (s - t)) - b / c) * sectionPhase c t y := by
    rw [sectionPhase, sectionPhase, sectionPhase, sub_mul, mul_left_comm, ← gridPhase_add,
      show y * (s - t) + y * t = y * s by ring, ← mul_assoc, div_mul_cancel₀ _ ne]
  rw [eq, norm_mul, norm_sectionPhase, hc, mul_one]

/-- Compare two affine fits, even when only half the section is usable. -/
theorem compare_slopes_bounded {x r d s t : ℝ} (hd : 0 < d) (hd' : d ≤ r / 4)
    (band : 2 * d * |s - t| ≤ 1 / 4)
    {G : Set ℝ} (mg : MeasurableSet G) (sub : G ⊆ Icc x (x + 2 * r))
    (size : r ≤ volume.real G) {c : ℂ} (hc : ‖c‖ = 1) (b : ℂ)
    (H : ℝ → ℂ) (mh : Measurable H) {M : ℝ} (nh : ∀ y, ‖H y‖ ≤ M) :
    r * d * |s - t| ≤ 3 * ((∫ y in G, ‖H y - sectionPhase c s y‖) +
        ∫ y in G, ‖H y - sectionPhase b t y‖) := by
  have bound := slope_on_half hd hd' band mg sub size (b / c)
  simp_rw [← section_difference hc b] at bound
  have int (a : ℂ) (v : ℝ) : IntegrableOn (fun y => ‖H y - sectionPhase a v y‖) G := by
    apply ((integrableOn_const (C := M + ‖a‖) measure_Icc_lt_top.ne).mono_set sub).mono'
      (mh.sub (continuous_sectionPhase a v).measurable).norm.aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le ..).trans (add_le_add (nh _) (norm_sectionPhase ..).le)
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_add (int c s) (int b t)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((int c s).add (int b t))
  exact ae_of_all _ fun y =>
    (norm_sub_le_norm_sub_add_norm_sub _ (H y) _).trans_eq (by rw [norm_sub_rev _ (H y)]; rfl)

theorem compare_slopes {x r d s t : ℝ} (hd : 0 < d) (hd' : d ≤ r / 4)
    (band : 2 * d * |s - t| ≤ 1 / 4)
    {G : Set ℝ} (mg : MeasurableSet G) (sub : G ⊆ Icc x (x + 2 * r))
    (size : r ≤ volume.real G) {c : ℂ} (hc : ‖c‖ = 1) (b : ℂ)
    (H : ℝ → ℂ) (mh : Measurable H) (nh : ∀ y, ‖H y‖ = 1) :
    r * d * |s - t| ≤ 3 * ((∫ y in G, ‖H y - sectionPhase c s y‖) +
        ∫ y in G, ‖H y - sectionPhase b t y‖) :=
  compare_slopes_bounded hd hd' band mg sub size hc b H mh (fun y => (nh y).le)

/-- For a short window the phase cannot wrap on a quarter-length increment. -/
theorem window_slope_bounded {x r s t : ℝ} (hr : 0 < r) (small : r * |s - t| ≤ 1 / 2)
    {c : ℂ} (hc : ‖c‖ = 1) (b : ℂ) (H : ℝ → ℂ) (mh : Measurable H)
    {M : ℝ} (nh : ∀ y, ‖H y‖ ≤ M) :
    r ^ 2 * |s - t| ≤ 12 * ((∫ y in Icc x (x + 2 * r), ‖H y - sectionPhase c s y‖) +
        ∫ y in Icc x (x + 2 * r), ‖H y - sectionPhase b t y‖) := by
  have size : r ≤ volume.real (Icc x (x + 2 * r)) := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    linarith
  have band : 2 * (r / 4) * |s - t| ≤ 1 / 4 := by linarith
  linarith only [compare_slopes_bounded (by positivity) le_rfl band measurableSet_Icc
    Subset.rfl size hc b H mh nh]

theorem window_slope {x r s t : ℝ} (hr : 0 < r) (small : r * |s - t| ≤ 1 / 2)
    {c : ℂ} (hc : ‖c‖ = 1) (b : ℂ) (H : ℝ → ℂ) (mh : Measurable H)
    (nh : ∀ y, ‖H y‖ = 1) :
    r ^ 2 * |s - t| ≤ 12 * ((∫ y in Icc x (x + 2 * r), ‖H y - sectionPhase c s y‖) +
        ∫ y in Icc x (x + 2 * r), ‖H y - sectionPhase b t y‖) :=
  window_slope_bounded hr small hc b H mh (fun y => (nh y).le)

end SquarePacking.WastedSpace.SharpWaste
