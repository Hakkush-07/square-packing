module

public import SquarePacking.WastedSpace.SharpWaste.Charging.KernelBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating one jump through the fixed kernel

On a normal line the derivative in the observation point is minus
the derivative in the integration variable. The kernel vanishes at
both ends of the chosen interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def kernel (d : TransportDirection) (p : Point) (x y : ℝ) :=
  angleKernel (d.physical p - d.physical (x, y))

def rate (d : TransportDirection) (p z : Point) :=
  fderiv ℝ angleKernel (d.physical p - d.physical z) (d.physical (0, 1))

theorem rate_cont (d : TransportDirection) (p : Point) : Continuous (rate d p) :=
  ((contDiff_angleKernel.continuous_fderiv (by simp)).comp
    (continuous_const.sub d.physical.continuous)).clm_apply continuous_const

theorem rate_bound : ∃ M > (0 : ℝ), ∀ d p z, |rate d p z| ≤ M := by
  obtain ⟨m,hm⟩ := (compact_angleKernel.fderiv ℝ).exists_bound_of_continuous
    (contDiff_angleKernel.continuous_fderiv (by simp))
  refine ⟨m + 1, by linarith [(norm_nonneg _).trans (hm 0)], fun d p z => ?_⟩
  unfold rate
  rw [← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [d.physical.norm_map, Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
  exact (hm _).trans (by linarith)

variable {d : TransportDirection} {p : Point} {x y : ℝ}

theorem kernel_near (h : kernel d p x y ≠ 0) :
    |p.1 - x| ≤ 1 / 200 ∧ |p.2 - y| ≤ 1 / 200 := by
  have z := kernel_small (z := d.physical p - d.physical (x, y)) h d
  simpa only [map_sub, LinearIsometryEquiv.symm_apply_apply, Prod.fst_sub, Prod.snd_sub] using z

theorem rate_near (h : rate d p (x, y) ≠ 0) :
    |p.1 - x| ≤ 1 / 200 ∧ |p.2 - y| ≤ 1 / 200 := by
  apply kernel_near (d := d)
  intro e
  have low : IsLocalMin angleKernel (d.physical p - d.physical (x, y)) :=
    Filter.Eventually.of_forall fun q => (le_of_eq e).trans (angleKernel_nonneg q)
  exact h (congrArg (fun L : Point →L[ℝ] ℝ => L (d.physical (0, 1))) low.fderiv_eq_zero)

theorem rate_int (d : TransportDirection) (p : Point) (x : ℝ)
    {a b : ℝ} (ab : a ≤ b) :
    (∫ y in Icc a b, rate d p (x, y)) = kernel d p x a - kernel d p x b := by
  have der (u : ℝ) : HasDerivAt (fun y => -kernel d p x y) (rate d p (x, u)) u := by
    have l : HasDerivAt (fun y : ℝ => (x, y)) (0, 1) u :=
      (hasDerivAt_const u x).prodMk (hasDerivAt_id' _)
    have t := (d.physical.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt u l).const_sub
      (d.physical p)
    have h := ((contDiff_angleKernel.differentiable (by simp)
      (d.physical p - d.physical (x, u))).hasFDerivAt.comp_hasDerivAt u t).neg
    simpa only [Function.comp_def, map_neg, neg_neg] using! h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y)
      (((rate_cont d p).comp (continuous_const.prodMk continuous_id')).intervalIntegrable _ _),
    neg_sub_neg]

def jumpStep (c a b y : ℝ) := if y ≤ c then a else b

theorem step_int (d : TransportDirection) (p : Point) (x : ℝ)
    {c : ℝ} (hc : c ∈ side p.2) (a b : ℝ) :
    IntegrableOn (fun y => rate d p (x, y) * jumpStep c a b y) (side p.2) ∧
    |∫ y in side p.2, rate d p (x, y) * jumpStep c a b y| = |b - a| * kernel d p x c := by
  let l := p.2 - 1 / 50
  let r := p.2 + 1 / 50
  let f := fun y => rate d p (x, y)
  have cf : Continuous f := (rate_cont d p).comp (continuous_const.prodMk continuous_id')
  have eq (y) : f y * jumpStep c a b y =
      (Iic c).indicator (fun u => f u * (a - b)) y + f y * b := by
    by_cases h : y ≤ c
    · rw [indicator_of_mem (show y ∈ Iic c from h), jumpStep, ite_eq_left h]; ring
    rw [indicator_of_notMem (show y ∉ Iic c from h), jumpStep, ite_eq_right h,zero_add]
  change IntegrableOn (fun y => f y * _) (Icc l r) ∧ |∫ y in Icc l r, f y * _| = _
  simp_rw [eq]
  have i₀ : IntegrableOn (fun y => f y * (a - b)) (Icc l r) := cf.integrableOn_Icc.mul_const _
  have i₁ := i₀.indicator (measurableSet_Iic (a := c))
  have i₂ : IntegrableOn (fun y => f y * b) (Icc l r) := cf.integrableOn_Icc.mul_const _
  have kl : kernel d p x l = 0 := by
    by_contra nz; have h := (kernel_near nz).2; unfold l at h; linarith [abs_le.mp h]
  have kr : kernel d p x r = 0 := by
    by_contra nz; have h := (kernel_near nz).2; unfold r at h; linarith [abs_le.mp h]
  refine ⟨i₁.add i₂, ?_⟩
  have lr : l ≤ r := hc.1.trans hc.2
  have sub : Icc l r ∩ Iic c = Icc l c := by
    ext y; simp only [mem_inter_iff,mem_Icc,mem_Iic]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hc.2⟩,h.2⟩⟩
  rw [integral_add i₁ i₂, setIntegral_indicator measurableSet_Iic, sub,
    integral_mul_const,integral_mul_const, show (∫ y in Icc l c, f y) = _ from rate_int d p x hc.1,
    show (∫ y in Icc l r, f y) = _ from rate_int d p x lr, kl,kr]
  rw [show (0 - kernel d p x c) * (a - b) + (0 - 0) * b = (b - a) * kernel d p x c by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ kernel d p x c from angleKernel_nonneg _)]

end SquarePacking.WastedSpace.SharpWaste.Charging
