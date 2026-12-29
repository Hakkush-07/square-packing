module

public import SquarePacking.Deficiency.WallAllocation.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Column energy in the common strip coordinates

The identities d² R = 1 and d = e² remove the scale exactly.
The enumerated physical strips may change with the packing. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Filter LocalEstimates
open scoped Topology

theorem exact_scale {E : ℝ} (pe : 0 < E) :
    let e := E ^ (-1 / 3 : ℝ)
    (e ^ 2) ^ 2 * (E / e) = 1 := by
  intro e
  have eq : e ^ 3 = E⁻¹ := by
    unfold e
    rw [← Real.rpow_mul_natCast pe.le, show (-1 / 3 : ℝ) * ↑(3 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have pos : 0 < e := Real.rpow_pos_of_pos pe _
  calc
    _ = e ^ 3 * E := by field_simp
    _ = 1 := by rw [eq, inv_mul_cancel₀ pe.ne']

theorem rescale_cell {d R : ℝ} (pr : 0 < R) (scale : d ^ 2 * R = 1)
    (g : Point → ℝ) (x : ℝ) (i : ℤ) :
    (∫ t in cell R i, g (x, t) ^ 2) =
      ∫ y in Icc (0 : ℝ) 1, (g (x, i * R + R * y) / d) ^ 2 := by
  have step := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun t => g (x, t) ^ 2) R (i * R)
  rw [mul_zero, zero_add, mul_one, show R + i * R = (i + 1 : ℝ) * R by ring,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le
      (by linarith : (i : ℝ) * R ≤ (i + 1 : ℝ) * R), smul_eq_mul] at step
  rw [cell, integral_Ico_eq_integral_Ioc, ← step, integral_Icc_eq_integral_Ioc]
  simp_rw [div_pow, add_comm ((i : ℝ) * R)]
  rw [integral_div]
  have nd := left_ne_zero_of_mul (ne_of_eq_of_ne scale one_ne_zero)
  apply (eq_div_iff nd).mpr
  rw [mul_comm _ (d ^ 2), ← mul_assoc, scale, one_mul]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {u : α × ℝ → ℝ} {K : ℝ}

theorem strip_integral (mu : Measurable u) (size : ∀ z, |u z| ≤ K)
    (outside : ∀ z, z.2 ∉ Icc (0 : ℝ) 1 → u z = 0) :
    let ν := (Measure.count : Measure α).prod (volume : Measure ℝ)
    Integrable (fun z => u z ^ 2) ν ∧
    (∫ z, u z ^ 2 ∂ν) = ∑ a : α, ∫ y in Icc (0 : ℝ) 1, u (a, y) ^ 2 := by
  intro ν
  let S := (univ : Set α) ×ˢ Icc (0 : ℝ) 1
  have ms : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have fin : ν S < ∞ := by
    rw [show ν S = _ from Measure.prod_prod _ _]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_Icc_lt_top
  have sq := mu.pow_const 2
  have eq : S.indicator (fun z => u z ^ 2) = fun z => u z ^ 2 := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    rw [indicator_of_notMem hz, outside z (fun h => hz ⟨mem_univ _, h⟩), zero_pow (by decide)]
  have int : Integrable (fun z => u z ^ 2) ν := by
    rw [← eq, integrable_indicator_iff ms]
    apply (integrableOn_const fin.ne (C := K ^ 2)).mono' sq.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖u z ^ 2‖ ≤ K ^ 2
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (size z) 2
  refine ⟨int, ?_⟩
  rw [integral_prod _ int, integral_count]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
    simp [hy, outside (a, y) hy]

omit [Fintype α] in
/-- Keep all the original cap entries, including zero entries.
Only magnitudes have to converge to compute the energies. -/
theorem energy_limit {d R x : ℕ → ℝ} {g : ℕ → Point → ℝ} {F : ℕ → Finset ℤ}
    (pr : ∀ n, 0 < R n) (scale : ∀ n, d n ^ 2 * R n = 1)
    (index : ∀ n, α ≃ ↥(F n)) (cg : ∀ n, Continuous (g n))
    (mu : Measurable u) (size : ∀ z, |u z| ≤ K)
    (outside : ∀ z, z.2 ∉ Icc (0 : ℝ) 1 → u z = 0) :
    let v := fun n a y => g n (x n, (index n a).val * R n + R n * y) / d n
    (∀ n a y, |v n a y| ≤ K) →
    (∀ a, ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n => |v n a y|) atTop (𝓝 |u (a, y)|)) →
    let ν := (Measure.count : Measure α).prod (volume : Measure ℝ)
    Tendsto (fun n => captured (g n) (R n) (F n) (x n)) atTop (𝓝 ((∫ z, u z ^ 2 ∂ν) / 2)) := by
  let _ := Fintype.ofEquiv ↥(F 0) (index 0).symm
  intro v bound lim ν
  have per (a) : Tendsto (fun n => ∫ y in Icc (0 : ℝ) 1, v n a y ^ 2) atTop
      (𝓝 (∫ y in Icc (0 : ℝ) 1, u (a, y) ^ 2)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => K ^ 2)
    · intro n
      have cont : Continuous (v n a) := ((cg n).comp (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id)))).div_const _
      exact (cont.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (bound n a y) _
    filter_upwards [lim a] with y hy
    simpa only [sq_abs] using hy.pow 2
  rw [(strip_integral mu size outside).2]
  apply ((tendsto_finsetSum Finset.univ (fun a _ => per a)).div_const 2).congr'
  exact Eventually.of_forall fun n => by
    dsimp only [captured]
    rw [← Finset.sum_attach (F n)]
    have same := (index n).sum_comp (fun i => ∫ t in cell (R n) i.val, g n (x n, t) ^ 2)
    change (∑ a : α, ∫ y in Icc (0 : ℝ) 1, v n a y ^ 2) / 2 =
      (∑ i : ↥(F n), ∫ t in cell (R n) i.val, g n (x n, t) ^ 2) / 2
    rw [← same]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      (rescale_cell (pr n) (scale n) (g n) (x n) (index n i).val).symm

end SquarePacking.Deficiency.WallAllocation
