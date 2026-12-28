module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GapDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform offsets and their independent product for phase comparisons -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter

def offsets (l : ℝ) : Measure ℝ :=
  (ENNReal.ofReal l)⁻¹ • volume.restrict (Icc 0 l)

def offsetPairs (l : ℝ) : Measure Point := (offsets l).prod (offsets l)

variable {l : ℝ}

theorem offsets_probability (pl : 0 < l) : IsProbabilityMeasure (offsets l) := by
  constructor
  rw [offsets,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Real.volume_Icc,sub_zero,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pl).ne'
      ENNReal.ofReal_ne_top]

theorem pair_probability (pl : 0 < l) : IsProbabilityMeasure (offsetPairs l) := by
  let := offsets_probability pl
  unfold offsetPairs
  infer_instance

theorem offset_mass (pl : 0 < l) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ l) (ord : a ≤ b) :
    (offsets l).real (Icc a b) = (b - a) / l := by
  rw [measureReal_def,offsets,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc,inter_eq_self_of_subset_left (Icc_subset_Icc ha hb),
    Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal pl.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ord),div_eq_inv_mul]

theorem offset_support (pl : 0 < l) :
    ∀ᵐ z ∂offsetPairs l, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l := by
  let := offsets_probability pl
  let := pair_probability pl
  have mass : offsets l (Icc 0 l) = 1 := by
    rw [offsets,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Icc,
      inter_self,Real.volume_Icc,sub_zero,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pl).ne'
        ENNReal.ofReal_ne_top]
  rw [ae_iff]
  change offsetPairs l (Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)ᶜ = 0
  rw [measure_compl (measurableSet_Icc.prod measurableSet_Icc) (measure_ne_top _ _),
    measure_univ,offsetPairs,Measure.prod_prod,mass,mul_one,tsub_self]

theorem average_offsets (pl : 0 < l) (x : ℝ) (f : ℝ → ℝ) :
    (∫ u, f (x + u) ∂offsets l) = (∫ t in x..x + l, f t) / l := by
  rw [offsets,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal pl.le,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le pl.le,
    intervalIntegral.integral_comp_add_left,add_zero,div_eq_inv_mul]

def endQuarters (l : ℝ) := Icc 0 (l / 4) ×ˢ Icc (3 * l / 4) l

theorem end_quarters (pl : 0 < l) :
    MeasurableSet (endQuarters l) ∧ (offsetPairs l).real (endQuarters l) = 1 / 16 ∧
    ∀ z ∈ endQuarters l, 0 ≤ z.1 ∧ z.2 ≤ l ∧ l / 2 ≤ z.2 - z.1 := by
  let := offsets_probability pl
  refine ⟨measurableSet_Icc.prod measurableSet_Icc,?_,?_⟩
  · rw [endQuarters,offsetPairs,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,
      ← measureReal_def,← measureReal_def,offset_mass pl le_rfl (by linarith) (by linarith),
      offset_mass pl (by linarith) le_rfl (by linarith)]
    field_simp
    ring
  rintro z ⟨x,y⟩
  exact ⟨x.1,y.2,by linarith [x.2,y.1]⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
