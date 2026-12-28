module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Deviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interval length, mean square error and tails
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

variable {g α b e : ℝ → ℝ} {Q E x a ρ l s v : ℝ}

theorem compare_energy (mb : Measurable b)
    (cost : (∫⁻ t, ENNReal.ofReal (e t)) ≤ ENNReal.ofReal E)
    (cmp : ∀ t, g t ^ 2 ≤ b t ^ 2 + e t) :
    traceEnergy g ≤ traceEnergy b + ENNReal.ofReal E := by
  refine le_trans ?_ (add_le_add le_rfl cost)
  unfold traceEnergy
  have m : Measurable (fun t => ENNReal.ofReal (b t ^ 2)) := (mb.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left m]
  exact lintegral_mono fun t => (ENNReal.ofReal_le_ofReal (cmp t)).trans (ENNReal.ofReal_add_le ..)

theorem energy_range (mg : Measurable g) (mb : Measurable b) (nv : 0 ≤ v)
    (nq : 0 ≤ Q) (ne : 0 ≤ E)
    (low : ENNReal.ofReal (Q - v) ≤ traceEnergy g)
    (up : traceEnergy g ≤ ENNReal.ofReal (Q + v))
    (cost : (∫⁻ t, ENNReal.ofReal (e t)) ≤ ENNReal.ofReal E)
    (cmp : ∀ t, |g t ^ 2 - b t ^ 2| ≤ e t) :
    ENNReal.ofReal (Q - (v + E)) ≤ traceEnergy b ∧
    traceEnergy b ≤ ENNReal.ofReal (Q + (v + E)) := by
  constructor
  · rw [← sub_sub,ENNReal.ofReal_sub _ ne,tsub_le_iff_right]
    exact low.trans (compare_energy mb cost fun t => by
      linarith only [(abs_le.mp (cmp t)).2])
  rw [← add_assoc,ENNReal.ofReal_add (by positivity) ne]
  exact (compare_energy mg cost (fun t => by linarith only [(abs_le.mp (cmp t)).1])).trans
    (add_le_add up le_rfl)

theorem block_energy (l s H : ℝ) :
    traceEnergy (block (Icc l s) H) = ENNReal.ofReal ((s - l) * H ^ 2) := by
  have eq : (fun t => ENNReal.ofReal (block (Icc l s) H t ^ 2)) =
      (Icc l s).indicator (fun _ => ENNReal.ofReal (H ^ 2)) := by
    funext t
    by_cases ht : t ∈ Icc l s
    · simp [block,ht]
    simp [block,ht]
  unfold traceEnergy
  rw [eq,lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]

theorem block_length (px : 0 < x) (pa : 0 < a) (small : v < Q)
    (low : ENNReal.ofReal (Q - v) ≤ traceEnergy (block (Icc l s) (a / x ^ 12)))
    (up : traceEnergy (block (Icc l s) (a / x ^ 12)) ≤ ENNReal.ofReal (Q + v))
    (nv : 0 ≤ v) :
    l < s ∧ |(s - l) / x ^ 24 - Q / a ^ 2| ≤ v / a ^ 2 := by
  rw [block_energy] at low up
  have b : (s - l) * (a / x ^ 12) ^ 2 ≤ Q + v :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp up
  have p := sub_pos.mpr small
  have pos := (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr p).trans_le low))
  have h := (ENNReal.ofReal_le_ofReal_iff pos.le).mp low
  have le : l < s := by
    by_contra! no
    exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) (sq_nonneg _))
  refine ⟨le,abs_le.mpr ⟨?_,?_⟩⟩
  · field_simp at h ⊢
    linarith only [h]
  field_simp at b ⊢
  linarith only [b]

theorem squared_distance {y z : ℝ} (ny : 0 ≤ y) (nz : 0 ≤ z) :
    (y - z) ^ 2 ≤ |y ^ 2 - z ^ 2| := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ y + z),← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

/-- The same error controls the energy on both tails, for any fixed
positive separation from the middle inclination in scaled units. -/
theorem tail_energy (px : 0 < x) (pa : 0 < a) (pr : 0 < ρ)
    (mg : Measurable g) (ng : ∀ t, 0 ≤ g t)
    (cost : (∫⁻ t, ENNReal.ofReal (e t)) ≤ ENNReal.ofReal E)
    (cmp : ∀ t, |g t ^ 2 - block (Icc l s) (a / x ^ 12) t ^ 2| ≤ e t) :
    (∫⁻ t in {t | ρ ≤ |g t * x ^ 12 - a|}, ENNReal.ofReal (g t ^ 2)) ≤
      ENNReal.ofReal ((1 + a / ρ) * E) := by
  have pc : 0 ≤ 1 + a / ρ := by positivity
  rw [ENNReal.ofReal_mul pc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((setLIntegral_le_lintegral {t | ρ ≤ |g t * x ^ 12 - a|} _).trans cost) zero_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have meas : MeasurableSet {t | ρ ≤ |g t * x ^ 12 - a|} := by
    exact measurableSet_le measurable_const ((mg.mul_const _).sub_const _).norm
  filter_upwards [ae_restrict_mem meas] with t ht
  change ρ ≤ |g t * x ^ 12 - a| at ht
  rw [← ENNReal.ofReal_mul pc]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cmp t) pc)
  unfold block
  by_cases on : t ∈ Icc l s
  · rw [indicator_of_mem on,sq_sub_sq,abs_mul,
      abs_of_nonneg (add_nonneg (ng _) (by positivity)),← mul_assoc,mul_comm (1 + _),
      mul_assoc]
    have far : ρ / x ^ 12 ≤ |g t - a / x ^ 12| := by
      rw [div_le_iff₀ (by positivity),← abs_of_pos (pow_pos px 12),← abs_mul,sub_mul,
        abs_of_pos (pow_pos px 12),div_mul_cancel₀ _ (by positivity)]
      exact ht
    have le : g t ≤ |g t - a / x ^ 12| * (1 + a / ρ) := by
      have h := mul_le_mul_of_nonneg_right far (show 0 ≤ a / ρ by positivity)
      rw [show ρ / x ^ 12 * (a / ρ) = a / x ^ 12 by field_simp] at h
      linarith only [h,le_abs_self (g t - a / x ^ 12)]
    rw [mul_comm] at le
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) le (ng _) (by
      have := ng t; positivity)
  rw [indicator_of_notMem on,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

end SquarePacking.WastedSpace.SharpWaste.Typical
