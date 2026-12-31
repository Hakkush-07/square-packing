module

public import SquarePacking.SquareCovering.Sharp.CoverRun
public import SquarePacking.SquareCovering.Sharp.WindowAngle
public import SquarePacking.WastedSpace.SharpWaste.Charging.TiltIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying all the local junction tests from a single moving section -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

theorem cover_buffer {v : Point → ℝ} {t₀ : ℝ} (F : TransverseFlow v t₀)
    (speed : ∀ p, ‖v p‖ ≤ 1) (tiles : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    {a b l r t : ℝ} (ab : a ≤ b) (lt : l ≤ t) (tr : t + 1 ≤ r) :
    (∫ x in Icc (F.position t a + 1) (F.position t b - 1), density tiles L 12 (d.physical (x, t))) ≤
      Restart.swept F (density tiles L 200 ∘ d.physical) a b l r := by
  let w := density tiles L 200 ∘ d.physical
  let J := Icc (F.position t a + 1) (F.position t b - 1)
  let g := fun u => ∫ x in Icc (F.position u a) (F.position u b), w (x, u)
  let f := fun x : ℝ => density tiles L 12 (d.physical (x, t))
  have cw : Continuous w := (continuous_density _ _ _).comp d.physical.continuous
  have cg : Continuous g := continuous_swept F cw ab
  have cf : Continuous f := (continuous_density _ _ _).comp
    (d.physical.continuous.comp (continuous_id'.prodMk continuous_const))
  have step (u : ℝ) (hu : u ∈ Icc t (t + 1)) : (∫ x in J, f x) ≤ g u := by
    have dt : dist u t ≤ 1 := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2]
    have shift (c) : |F.position u c - F.position t c| ≤ 1 := by
      have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul u t
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at lip
      exact lip.trans dt
    have cs : Continuous (fun x : ℝ => w (x, u)) :=
      cw.comp (continuous_id'.prodMk continuous_const)
    have high (x : ℝ) : f x ≤ w (x, u) := by
      have near : dist (d.physical (x, t)) (d.physical (x, u)) ≤ 5 := by
        rw [d.physical.dist_map, Prod.dist_eq, dist_self, dist_comm t u]
        exact max_le (by norm_num) (by linarith)
      exact ENNReal.toReal_mono (localMass_ne_top _ _ 200 _)
        (Finset.sum_le_sum fun _ _ => measure_mono (inter_subset_inter
          ((disk_mono _ (by norm_num : (12 : ℝ) ≤ 30)).trans (shift_disk near).2.1) Subset.rfl))
    apply (integral_mono (μ := volume.restrict J) cf.integrableOn_Icc
      cs.integrableOn_Icc high).trans
    apply setIntegral_mono_set cs.integrableOn_Icc (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    exact Filter.Eventually.of_forall (fun x hx =>
      ⟨by linarith [hx.1, abs_le.mp (shift a)], by linarith [hx.2, abs_le.mp (shift b)]⟩)
  have avg := setIntegral_mono_on (μ := volume)
    (integrableOn_const (C := ∫ x in J, f x) measure_Icc_lt_top.ne)
    cg.integrableOn_Icc measurableSet_Icc step
  rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left zero_le_one,
    one_smul] at avg
  rw [Restart.swept, intervalIntegral.integral_of_le (by linarith : l ≤ r),
    ← integral_Icc_eq_integral_Ioc]
  exact avg.trans (setIntegral_mono_set cg.integrableOn_Icc
    (ae_of_all _ fun _ => integral_nonneg fun _ => ENNReal.toReal_nonneg)
    (Filter.Eventually.of_forall (Icc_subset_Icc lt tr)))

theorem cover_tilt_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (anchor : s ∈ Icc l r) (hu : u ∈ Icc l r) :
    sectionTilt t L δ d (F.position u a) (F.position u b) u ≤
      2 * sectionTilt t L δ d a b s + (98 * kernelVariation * K) *
        Restart.swept F (density t L 200 ∘ d.physical) a b l r := by
  let v := d.sectionVelocity (speed t L δ)
  let w := density t L 200 ∘ d.physical
  let A := 9 * kernelVariation * K
  let J := 40 * kernelVariation * K
  have vv := variation_nonneg
  have na : 0 ≤ A := by unfold A; positivity
  have nj : 0 ≤ J := by unfold J; positivity
  have cw : Continuous w := (continuous_density t L 200).comp d.physical.continuous
  have cv := (flow c hl h hp hs d).1
  have vel (p) : ‖v p‖ ≤ 1 := (velocity_norm t L hp d p).trans (by linarith [Real.pi_le_four])
  have line (y) : Continuous (fun x => d.physical (x, y)) :=
    d.physical.continuous.comp (continuous_id'.prodMk continuous_const)
  let S := Icc (F.position u a) (F.position u b)
  have cm := vector_continuous t L hp hs
  have est {f : UnitSquare → ℝ} (bound : ∀ q, |f q| ≤ δ)
      (size : ∀ p, |average t L f p| ≤ ‖vector t L δ p‖)
      (gf : ∀ p, ‖fderiv ℝ (average t L f) p‖ ≤ kernelVariation * (9 * (K * density t L 12 p))) :
      IntegrableOn (fun x => |average t L f (d.physical (x, u))|) S ∧
      (∫ x in S, |average t L f (d.physical (x, u))|) ≤ sectionTilt t L δ d a b s +
        (A + J) * Restart.swept F w a b l r := by
    have cf : ContDiff ℝ 1 (average t L f) := (average_regular t L bound).of_le (by simp)
    refine ⟨(cf.continuous.comp (line u)).abs.integrableOn_Icc, ?_⟩
    let g := average t L f ∘ d.physical
    have cg : ContDiff ℝ 1 g := cf.comp d.physical.toContinuousLinearEquiv.contDiff
    have fee (p) : ‖fderiv ℝ g p‖ + |transverseDerivative v p| ≤ (A + J) * w p := by
      rw [add_mul]
      apply add_le_add _ (window_rate c hl hk h hp hs d p)
      apply (d.norm_fderiv_physical cf.differentiable_one p).trans_le
      apply (gf _).trans
      rw [show kernelVariation * (9 * (K * density t L 12 (d.physical p))) =
        A * density t L 12 (d.physical p) by unfold A; ring]
      exact mul_le_mul_of_nonneg_left (density_mono t L (by norm_num) _) na
    have test := material_integral F cv vel cg (w := fun p => (A + J) * w p)
      (continuous_const.mul cw) (fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun _ => (average_bound t L bound _).trans (by linarith [Real.pi_le_four])) fee anchor hu a b
    rw [swept_multiple] at test
    apply test.trans
    exact add_le_add (integral_mono (cf.continuous.comp (line s)).abs.integrableOn_Icc
      (cm.comp (line s)).norm.integrableOn_Icc (fun _ => size _)) le_rfl
  obtain ⟨ix,x⟩ := est (abs_signedCap_le hp.le) (fun p => Complex.abs_re_le_norm
    (vector t L δ p)) (fun p => (gradients c hl h hp hs p).1)
  obtain ⟨iy,y⟩ := est (cross_bound hp hs) (fun p => Complex.abs_im_le_norm
    (vector t L δ p)) (fun p => (gradients c hl h hp hs p).2.1)
  have le := add_le_add x y
  rw [← integral_add ix iy] at le
  apply le_trans _ (le.trans_eq (by unfold A J w; ring))
  exact integral_mono (cm.comp (line u)).norm.integrableOn_Icc (ix.add iy)
    (fun x => Complex.norm_le_abs_re_add_abs_im (vector t L δ (d.physical (x, u))))

end SquarePacking.SquareCovering.Sharp
