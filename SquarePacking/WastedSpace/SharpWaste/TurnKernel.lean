module

public import SquarePacking.Fourier.SmoothedMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quarter-turn symmetry for the angle kernel

A smooth bump is even. Averaging it with its quarter turn ensures
invariance under all four board rotations, with the same support
bound and total mass.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

def boardTurn (L : ℝ) : Point ≃ₜ Point where
  toFun p := (p.2,L - p.1)
  invFun p := (L - p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_snd.prodMk (continuous_const.sub continuous_fst)
  continuous_invFun := (continuous_const.sub continuous_snd).prodMk continuous_fst

theorem boardTurn_volume (L : ℝ) : MeasurePreserving (boardTurn L) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((volume : Measure ℝ).measurePreserving_sub_left L)).comp Measure.measurePreserving_swap

def baseAngleKernel : Point → ℝ := spatialMollifier (1 / 200)

private theorem even_kernel (z : Point) : baseAngleKernel (-z) = baseAngleKernel z := by
  unfold baseAngleKernel spatialMollifier rescaleField orientationKernel
  rw [smul_neg]
  change _ * orientationBump.normed volume (Complex.equivRealProdCLM.symm (-_)) = _
  rw [map_neg,orientationBump.normed_neg]
  rfl

private theorem small_kernel {z : Point} (nz : baseAngleKernel z ≠ 0) :
    ‖Complex.equivRealProdCLM.symm z‖ < 1 / 200 := by
  have h : orientationKernel ((3 / (1 / 200 : ℝ)) • z) ≠ 0 :=
    fun hz => nz (by simp only [baseAngleKernel,spatialMollifier,rescaleField,hz,mul_zero])
  let c := Complex.equivRealProdCLM.symm
  have h' : c ((3 / (1 / 200 : ℝ)) • z) ∈ Metric.ball (0 : ℂ) orientationBump.rOut := by
    rw [← orientationBump.support_normed_eq (μ := volume)]
    exact h
  change dist _ (0 : ℂ) < 3 at h'
  rw [map_smul,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / (1 / 200))] at h'
  change ‖c z‖ < _
  linarith

def angleKernel (z : Point) : ℝ := (baseAngleKernel z + baseAngleKernel (boardTurn 0 z)) * (1 / 2)

theorem angleKernel_turn (z : Point) : angleKernel (boardTurn 0 z) = angleKernel z := by
  have h : boardTurn 0 (boardTurn 0 z) = -z := by ext <;> simp [boardTurn]
  rw [angleKernel,angleKernel,h,even_kernel,add_comm]

theorem contDiff_angleKernel : ContDiff ℝ ∞ angleKernel := by
  have c : ContDiff ℝ ∞ baseAngleKernel := contDiff_spatialMollifier _
  have r : ContDiff ℝ ∞ (boardTurn 0) :=
    contDiff_snd.prodMk (contDiff_const.sub contDiff_fst)
  exact (c.add (c.comp r)).mul contDiff_const

theorem compact_angleKernel : HasCompactSupport angleKernel := by
  have k : HasCompactSupport baseAngleKernel :=
    compact_spatialMollifier (by norm_num : (0 : ℝ) < 1 / 200)
  exact (k.add (k.comp_homeomorph (boardTurn 0))).mul_right

theorem angleKernel_nonneg (x : Point) : 0 ≤ angleKernel x :=
  mul_nonneg (add_nonneg (spatialMollifier_nonneg _ _) (spatialMollifier_nonneg _ _)) (by norm_num)

theorem angleKernel_support (p : Point) :
    Function.support (fun x => angleKernel (p - x)) ⊆ disk p (1 / 200) := by
  intro x hx
  let c := Complex.equivRealProdCLM.symm
  change angleKernel (p - x) ≠ 0 at hx
  change dist (c x) (c p) < 1 / 200
  rw [dist_comm,dist_eq_norm,← map_sub]
  by_cases h : baseAngleKernel (p - x) = 0
  · have nz : baseAngleKernel (boardTurn 0 (p - x)) ≠ 0 := fun a => hx (by simp [angleKernel,h,a])
    have same (z : Point) : ‖c (boardTurn 0 z)‖ = ‖c z‖ := by
      rw [Complex.norm_def,Complex.norm_def,Complex.normSq_apply,Complex.normSq_apply]
      change Real.sqrt (z.2 * z.2 + (0 - z.1) * (0 - z.1)) =
        Real.sqrt (z.1 * z.1 + z.2 * z.2)
      congr 1
      ring
    rw [← same]
    exact small_kernel nz
  exact small_kernel h

theorem angleKernel_unit : (∫ z, angleKernel z) = 1 := by
  have k : Integrable baseAngleKernel :=
    (contDiff_spatialMollifier _).continuous.integrable_of_hasCompactSupport
      (compact_spatialMollifier (by norm_num : (0 : ℝ) < 1 / 200))
  have r := boardTurn_volume 0
  have m : (∫ z, baseAngleKernel z) = 1 :=
    integral_spatialMollifier (by norm_num : (0 : ℝ) < 1 / 200)
  have rot : Integrable (fun z => baseAngleKernel (boardTurn 0 z)) :=
    (r.integrable_comp k.aestronglyMeasurable).mpr k
  unfold angleKernel
  rw [integral_mul_const,integral_add k rot,
    r.integral_comp (boardTurn 0).measurableEmbedding baseAngleKernel,m]
  norm_num

end SquarePacking.WastedSpace.SharpWaste
