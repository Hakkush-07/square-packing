module

public import SquarePacking.CubePacking.SquareSections.Counting
public import SquarePacking.CubePacking.SquareSections.IntegratedArea
public import SquarePacking.CubePacking.Sections.SliceGeometry
public import SquarePacking.CubePacking.Sections.SquareDirections
public import SquarePacking.CubePacking.Sections.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From physical sections to clipped ramps

Project onto the last two intrinsic coordinates. A closed horizontal
fiber of the resulting band has endpoints clipped at zero and one.
The lower estimate suffices, including when the fiber is empty.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.CubePacking.SquareSections


private theorem clipped (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    max x 0 + max (x-a-b) 0 - max (x-a) 0 - max (x-b) 0 ≤
      b * max (min 1 (x/b) - max 0 ((x-a)/b)) 0 := by
  rw [mul_max_of_nonneg _ _ hb.le, mul_sub, mul_min_of_nonneg _ _ hb.le,
    mul_max_of_nonneg _ _ hb.le, mul_one, mul_zero,
    mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hb.ne']
  simp only [max_def, min_def]
  split_ifs <;> linarith

private theorem fiber (j : Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c h : ℝ) :
    moment j (h,c) + moment j (h+a+b,c) - moment j (h+a,c) - moment j (h+b,c) ≤
      b * volume.real (sectionBand a b c (height j - h)) := by
  let S := sectionBand a b c (height j - h)
  let width := fun v : ℝ => max (min 1 ((height j-h-c*v)/b) -
    max 0 ((height j-h-c*v-a)/b)) 0
  have hw : IntegrableOn width (Icc 0 1) volume := by
    exact (show Continuous width by unfold width; fun_prop).integrableOn_Icc
  have bound : (∫ v in Icc (0 : ℝ) 1, width v) ≤ volume.real S := by
    have hf : volume S ≠ ⊤ := measure_ne_top_of_subset
      (show S ⊆ rect 1 1 from inter_subset_left) (isCompact_Icc.prod isCompact_Icc).measure_ne_top
    apply (ENNReal.ofReal_le_iff_le_toReal hf).mp
    rw [ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall fun _ =>
        le_max_right ..), Measure.volume_eq_prod,
      Measure.prod_apply_symm (measurableSet_sectionBand ..)]
    refine le_trans ?_ (setLIntegral_le_lintegral (Icc 0 1) _)
    refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
    let x := height j - h - c*v
    have sub : Icc (max 0 ((x-a)/b)) (min 1 (x/b)) ⊆ (fun u => (u,v)) ⁻¹' S := by
      intro u hu
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := And.intro (max_le_iff.mp hu.1) (le_min_iff.mp hu.2)
      refine ⟨⟨⟨h₁,h₃⟩,hv⟩, ?_⟩
      change height j-h-a ≤ b*u+c*v ∧ b*u+c*v ≤ height j-h
      have h₂' := (div_le_iff₀ hb).mp h₂
      have h₄' := (le_div_iff₀ hb).mp h₄
      dsimp [x] at h₂' h₄'
      constructor <;> linarith
    refine le_trans ?_ (measure_mono sub)
    simp [width, x, Real.volume_Icc, ENNReal.ofReal_max]
  apply le_trans _ (mul_le_mul_of_nonneg_left bound hb.le)
  have hi (p) : IntegrableOn (ramp j p) (Icc 0 1) volume :=
    (show Continuous (ramp j p) by unfold ramp; fun_prop).integrableOn_Icc
  have step (v : ℝ) : ramp j (h,c) v + ramp j (h+a+b,c) v - ramp j (h+a,c) v -
      ramp j (h+b,c) v ≤ b * width v := by
    unfold ramp width
    convert clipped (height j-h-c*v) a b ha.le hb using 2 <;> ring_nf
  have h₁ := (hi (h,c)).add (hi (h+a+b,c))
  have h₂ := h₁.sub (hi (h+a,c))
  have H := integral_mono (h₂.sub (hi (h+b,c))) (hw.const_mul b) step
  rw [integral_sub' h₂ (hi _), integral_sub' h₁ (hi _), integral_add' (hi _) (hi _),
    integral_const_mul] at H
  exact H

def areaMass (q : UnitCube) :=
  ∑ j, (area j : ℝ) * volume.real (q.sectionAt (height j))

theorem area_difference (q : UnitCube) {a b c h : ℝ}
    (row : q.verticalRow = ![a, b, c]) (hc : q.center 2 = h + (a + b + c) / 2)
    (ha : 0 < a) (hb : 0 < b) :
    integratedArea (h,c) + integratedArea (h+a+b,c) - integratedArea (h+a,c) -
      integratedArea (h+b,c) ≤ 2 * a * b * (areaMass q / 100000) := by
  unfold integratedArea areaMass
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 < q.verticalRow 0 := by rw [row]; exact ha
  rw [q.section_area_eq _ hp, row, hc, Fin.sum_univ_three]
  change _ ≤ 2*a*b*((area j : ℝ)*(a⁻¹ * volume.real
    (sectionBand a b c (height j-(h+(a+b+c)/2)+(a+b+c)/2))) / 100000)
  rw [show height j - (h+(a+b+c)/2) + (a+b+c)/2 = height j-h by ring]
  have le := mul_le_mul_of_nonneg_left (fiber j ha hb c h)
    (show 0 ≤ 2 * (area j : ℝ) / 100000 by positivity)
  convert le using 1
  · ring
  · field_simp

end SquarePacking.CubePacking.SquareSections
