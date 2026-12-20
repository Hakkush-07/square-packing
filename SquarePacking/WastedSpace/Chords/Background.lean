module

public import SquarePacking.Fourier.RealPackingBackground
public import SquarePacking.Transport.RescaledFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal mode at a moving frequency

Rescale the physical coordinates by cos θ to use the unit-frequency
rectangle estimate. The cutoff distinguishes the chosen angle from
the other tiles. All error terms are charged to the same waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

open Fourier

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- The diagonal character with period c in each physical coordinate. -/
def wave (c : ℝ) (p : Point) : ℂ := gridPhase ((p.1 + p.2) / c)

theorem continuous_wave (c : ℝ) : Continuous (wave c) :=
  continuous_gridPhase.comp ((continuous_fst.add continuous_snd).div_const c)

private theorem unit_background {L : ℝ} (hl : 1 ≤ L) {C : Point → ℝ}
    (hC : ContDiff ℝ 1 C) (bd : ∀ p, |C p| ≤ 1)
    (hi : Integrable (fun p => ‖physicalGradient C p‖)) :
    ‖∫ p in rect L L, C p • wave 1 p‖ ≤ 4 * (∫ p, ‖physicalGradient C p‖) + 1 := by
  have est := real_background_of_incoming hl hl (m := 1) (n := 1) (S := 0) (c := 0)
    (w := 1) (ψ := fun _ => 1) one_ne_zero one_ne_zero hC contDiff_const bd
    (by simp) le_rfl (by simp [directional]) (by simp) hi
  have e (p : Point) : C p • wave 1 p =
      (C p : ℂ) * 1 * mode ((1 : ℤ) : ℝ) p.2 * mode ((1 : ℤ) : ℝ) p.1 := by
    simp [wave,mode,gridPhase_add,Complex.real_smul]; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)] at est
  have nn : 0 ≤ ∫ p, ‖physicalGradient C p‖ := integral_nonneg fun _ => norm_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm,ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have z : directional (1,0) (fun _ => 1) = fun _ => 0 := by funext; simp [directional]
  rw [z] at est
  simpa [directional] using est

private theorem rescaled {L c : ℝ} (hc : 0 < c) (C : Point → ℝ) :
    (∫ p in rect L L, C p • wave c p) =
      c ^ 2 • (∫ p in rect (L / c) (L / c), rescaleField 1 c C p • wave 1 p) := by
  let f := (rect L L).indicator fun p => C p • wave c p
  have eq : (fun p : Point => f (c • p)) = (rect (L / c) (L / c)).indicator
      (fun p => rescaleField 1 c C p • wave 1 p) := by
    ext p : 1
    have mem : c • p ∈ rect L L ↔ p ∈ rect (L / c) (L / c) := by
      simp only [rect,mem_prod,mem_Icc,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        le_div_iff₀ hc,mul_nonneg_iff_of_pos_left hc]
      rw [mul_comm c p.1, mul_comm c p.2]
    have w : wave c (c • p) = wave 1 p := by
      simp [wave, ← mul_add, mul_div_cancel_left₀ _ hc.ne']
    by_cases h : p ∈ rect (L / c) (L / c)
    · rw [indicator_of_mem h]
      unfold f
      rw [indicator_of_mem (mem.mpr h), w,rescaleField,one_mul]
    · exact (indicator_of_notMem (mt mem.mp h) _).trans (indicator_of_notMem h _).symm
  have key := Measure.integral_comp_smul_of_nonneg volume f c (hR := hc.le)
  have hm (x : ℝ) : MeasurableSet (rect x x) := measurableSet_Icc.prod measurableSet_Icc
  rw [eq, integral_indicator (hm (L / c)),
    show Module.finrank ℝ Point = 2 by simp [Point,Module.finrank_prod]] at key
  rw [key,smul_inv_smul₀ (pow_ne_zero 2 hc.ne')]
  exact (integral_indicator (hm L) (f := fun p =>
    C p • wave c p)).symm

private theorem scaled_background {L c : ℝ} (hl : 1 ≤ L) (hc : 0 < c) (hu : c ≤ 1)
    {C : Point → ℝ} (hC : ContDiff ℝ 1 C) (bd : ∀ p, |C p| ≤ 1)
    (hi : Integrable (fun p => ‖physicalGradient C p‖)) :
    ‖∫ p in rect L L, C p • wave c p‖ ≤ 4 * (∫ p, ‖physicalGradient C p‖) + 1 := by
  have smooth : ContDiff ℝ 1 (rescaleField 1 c C) := by
    unfold rescaleField; fun_prop
  have small (p) : |rescaleField 1 c C p| ≤ 1 := by simpa [rescaleField] using bd (c • p)
  have int : Integrable (fun p => ‖physicalGradient (rescaleField 1 c C) p‖) := by
    simp_rw [physicalGradient_rescaleField 1 c hC.differentiable_one,one_mul,norm_smul]
    exact (hi.comp_smul hc.ne').const_mul _
  have est := unit_background ((one_le_div hc).mpr (hu.trans hl)) smooth small int
  rw [integral_gradient_rescaleField zero_le_one hc hC.differentiable_one] at est
  rw [rescaled hc,norm_smul,Real.norm_of_nonneg (sq_nonneg c)]
  refine (mul_le_mul_of_nonneg_left est (sq_nonneg c)).trans ?_
  let B := ∫ p, ‖physicalGradient C p‖
  have nn : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  change c ^ 2 * (4 * (1 / c * B) + 1) ≤ 4 * B + 1
  rw [show c ^ 2 * (4 * (1 / c * B) + 1) = 4 * (c * B) + c ^ 2 by field_simp]
  gcongr
  · exact mul_le_of_le_one_left nn hu
  · exact pow_le_one₀ hc.le hu


/-- The diagonal contribution of tiles selected by an inclination cutoff. -/
theorem exists_wave_bound :
    ∃ K > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {b c : ℝ},
      1 ≤ L → 0 < b → b ≤ 1 → 0 < c → c ≤ 1 →
      ‖∑ i, (saturationBump ((P.tile i).inclination / (b / 2)) : ℝ) •
        ∫ p in (P.tile i).openTile, wave c p‖ ≤ 1 + K * (P.waste / b) := by
  obtain ⟨U,hU,comp⟩ := exists_background_comparison.{0}
  obtain ⟨V,hV,variation⟩ := exists_angularCutoff_variation.{0}
  refine ⟨2*U+8*V,by positivity,?_⟩
  intro L n P b c hL hb hb' hc hu
  have hl := zero_le_one.trans hL
  have he := P.waste_nonneg hl hl
  let Q := P.realCompletion hl hl
  let C := angularCutoff Q.tiles (b / 2)
  have smooth : ContDiff ℝ 1 C := (saturationBump.contDiff.comp
    ((contDiff_averagedInclination Q.tiles Q.disjoint).div_const (b / 2))).of_le (by simp)
  have bd (p : Point) : |C p| ≤ 1 := (abs_of_nonneg saturationBump.nonneg).le.trans
    saturationBump.le_one
  obtain ⟨ig,hg⟩ := variation _ Q.tiles Q.disjoint
    (Q.uncovered ▸ ENNReal.ofReal_ne_top) (half_pos hb)
  rw [Q.uncovered, ENNReal.toReal_ofReal he] at hg
  have bg := scaled_background hL hc hu smooth bd ig
  have cmp := comp _ P Q (half_pos hb) (by linarith) (wave c) (continuous_wave c)
    (by simp [wave])
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ U / (b / 2)),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at cmp
  apply cmp.trans
  refine (add_le_add le_rfl (bg.trans
    (add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 4)) le_rfl))).trans ?_
  exact le_of_eq (by field_simp; ring)

end SquarePacking.WastedSpace.Chords
