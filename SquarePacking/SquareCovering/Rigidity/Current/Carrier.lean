module

public import SquarePacking.SquareCovering.Rigidity.Current.Balance
public import SquarePacking.SquareCovering.Rigidity.ProjectionAverage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing a transported phase with the phases of the tile centers -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

def mask (m : ℕ) (q : UnitSquare) : ℝ :=
  max 0 (1 - 8 * √(m : ℝ) * q.inclination)

theorem mask_range (m : ℕ) (q : UnitSquare) : mask m q ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (sub_le_self _
    (mul_nonneg (by positivity) q.inclination_nonneg))⟩

def phase (d : TransportDirection) (q : UnitSquare) :=
  gridPhase ((d.sectionTile q).center.2 - 1 / 2)

def carrier (d : TransportDirection) (m : ℕ) (q : UnitSquare) (p : Point) :=
  (mask m q : ℂ) * value (d.sectionTile q) 1 (d.physical.symm p)

theorem carrier_le (d : TransportDirection) (m : ℕ) (q : UnitSquare) (p : Point) :
    ‖carrier d m q p‖ ≤ 1 := by
  rw [carrier, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mask_range m q).1]
  have v := value_le ((d.abs_sectionTile_angle q).le.trans q.inclination_le)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (d.physical.symm p)
  exact (mul_le_of_le_one_right (mask_range m q).1 v).trans (mask_range m q).2

theorem carrier_error (d : TransportDirection) (hm : 4 ≤ (m : ℝ))
    (q : UnitSquare) {p : Point} (hp : p ∈ q.closedTile) :
    ‖carrier d m q p - phase d q‖ ≤ 18 * √(m : ℝ) * q.inclination := by
  have h : d.physical.symm p ∈ (d.sectionTile q).closedTile := by
    simpa only [d.closedTile_sectionTile, mem_preimage, d.physical.apply_symm_apply] using hp
  have est := center_error _ h (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  rw [d.abs_sectionTile_angle] at est
  let V := value (d.sectionTile q) 1 (d.physical.symm p)
  have v : ‖V‖ ≤ 1 := value_le ((d.abs_sectionTile_angle q).le.trans q.inclination_le)
    ⟨zero_le_one, le_rfl⟩ _
  have e : ‖carrier d m q p - V‖ ≤ 1 - mask m q := by
    rw [norm_sub_rev]
    change ‖V - ↑(mask m q) * V‖ ≤ _
    rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (mask_range m q).2)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (mask_range m q).2) v
  have one : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hm])
  have cut : 1 - 8 * √(m : ℝ) * q.inclination ≤ mask m q := le_max_right ..
  apply (norm_sub_le_norm_sub_add_norm_sub _ V _).trans
  apply (add_le_add e est).trans
  linarith only [cut, mul_le_mul_of_nonneg_right one q.inclination_nonneg,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le q.inclination_nonneg]

/-- The interior average of the masked current, in physical coordinates. -/
def average (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) (z : Point) :=
  ∑ i, ∫ p in owned t L i, carrier d m (t i) p * (kernel m z p : ℂ)

theorem average_error (d : TransportDirection) (hm : 4 ≤ (m : ℝ)) (z : Point) :
    ‖average t L m d z - phaseAverage t L (kernel m z) (phase d)‖ ≤
      18 * √(m : ℝ) * ∑ i, (t i).inclination * (∫ p in owned t L i, kernel m z p) := by
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have k : Continuous (kernel m z) := by
    have e := (kernel_continuous m).comp
      (show Continuous (fun p : Point => (z, p)) by fun_prop)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using e
  rw [average, phaseAverage, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  let q := t i
  have ct : Continuous (carrier d m q) := by
    have v : Continuous (value (d.sectionTile q) 1) :=
      (continuous_const.mul (continuous_jump _)).add (continuous_gridPhase.comp continuous_snd)
    exact continuous_const.mul (v.comp d.physical.symm.continuous)
  have kc : Continuous (fun p => (kernel m z p : ℂ)) := Complex.continuous_ofReal.comp k
  have ci {F : Point → ℂ} (hf : Continuous F) : IntegrableOn F (owned t L i) :=
    (hf.continuousOn.integrableOn_compact q.isCompact_closedTile).mono_set
      ((owned_subset t L i).trans inter_subset_right)
  rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub
    (f := fun p => carrier d m (t i) p * (kernel m z p : ℂ))
    (g := fun p => phase d (t i) * (kernel m z p : ℂ)) (ci (ct.mul kc))
    (ci (continuous_const.mul kc)), ← mul_assoc, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((kernel_integrable mp z).integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem (measurable_owned t L i)] with p hp
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (kernel_nonneg ..)]
  exact mul_le_mul_of_nonneg_right (carrier_error d hm q (owned_subset t L i hp).2)
    (kernel_nonneg ..)

end Current

end Rigidity

end SquarePacking.SquareCovering
