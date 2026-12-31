module

public import SquarePacking.SquareCovering.Sharp.WindowProfile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of a transverse average and all interpolated slabs -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

namespace WindowProfile

variable {Q : WindowProfile}

def rate (t : Fin n → UnitSquare) (L C : ℝ) (d : TransportDirection) (p : Point) :=
  C * density t L 200 (d.physical p)

def row (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a b C u : ℝ) :=
  ∫ y in Icc (F.position u a) (F.position u b), rate t L C d (y, u)

def patch (Q : WindowProfile) (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (a σ u : ℝ) := |Q.uncut F a σ u - Q.rawError F a σ u|

def error (Q : WindowProfile) (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (a b C σ u : ℝ) := 2 * row F a b C u + Q.patch F a σ u

theorem rate_cont : Continuous (rate t L C d) :=
  continuous_const.mul ((continuous_density ..).comp d.physical.continuous)

theorem row_pos (nc : 0 ≤ C) : 0 ≤ row F a b C u :=
  integral_nonneg fun _ => mul_nonneg nc ENNReal.toReal_nonneg

theorem row_cont (ab : a ≤ b) : Continuous (row F a b C) :=
  continuous_swept F rate_cont ab

theorem row_integral (lr : l ≤ r) :
    (∫ u in Icc l r, row F a b C u) = swept F (rate t L C d) a b l r := by
  rw [swept, intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
  rfl

theorem error_pos (nc : 0 ≤ C) : 0 ≤ Q.error F a b C σ u :=
  add_nonneg (mul_nonneg (by norm_num) (row_pos nc)) (abs_nonneg _)

theorem Fits.mean_error (fit : Q.Fits F a b l r) (hp : 0 < δ)
    (grad : ∀ p, ‖fderiv ℝ (component t L δ d) p‖ ≤ rate t L C d p)
    (ht : u ∈ Icc l r) (hy : y ∈ Icc (F.position u a) (F.position u b)) :
    |Q.mean F a u - component t L δ d (y, u)| ≤ 2 * row F a b C u := by
  let f := component t L δ d
  have cf := smooth_component t L hp d
  let z := F.position u a
  have one (x) (hx : x ∈ Icc z (F.position u b)) :
      |f (x, u) - f (z, u)| ≤ row F a b C u := by
    refine (section_variation cf u hx).trans ?_
    have ct : Continuous (fun y => |transverseDerivative f (y, u)|) :=
      ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
    have ci : Continuous (fun y => rate t L C d (y, u)) :=
      rate_cont.comp (continuous_id'.prodMk continuous_const)
    apply integral_mono ct.integrableOn_Icc ci.integrableOn_Icc
    intro w
    have h := (fderiv ℝ f (w, u)).le_opNorm (1, 0)
    rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
    exact h.trans (grad _)
  have avg : |Q.mean F a u - f (z, u)| ≤ row F a b C u := by
    apply fit.weight.error
      (cf.continuous.comp ((continuous_const.add continuous_id').prodMk continuous_const))
    intro x hx
    exact one (z + x) ⟨le_add_of_nonneg_right hx.1, by unfold z; linarith [fit.room u ht, hx.2]⟩
  have h := one y hy
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (f (z, u)) _).trans ((add_le_add avg h).trans_eq (by ring))

theorem Fits.patch_cont (fit : Q.Fits F a b l r) (hp : 0 < δ) :
    Continuous (Q.patch F a σ) := by
  have cm : Continuous (Q.mean F a) :=
    continuous_wallMean _ _ fit.weight (smooth_component t L hp d).continuous
  exact ((fit.continuous hp σ).sub (cm.sub continuous_const).abs).abs

theorem Fits.error_cont (fit : Q.Fits F a b l r) (hp : 0 < δ) :
    Continuous (Q.error F a b C σ) :=
  (continuous_const.mul (row_cont fit.order)).add (fit.patch_cont hp)

theorem Fits.total (fit : Q.Fits F a b l r) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (cv : Continuous (d.sectionVelocity (speed t L δ))) (nc : 0 ≤ C)
    (grad : ∀ p, ‖fderiv ℝ (component t L δ d) p‖ ≤ rate t L C d p)
    (pw : 0 < W) (mass : W ≤ 2 * Q.M) (σ : ℝ) :
    W * (∫ u in Icc Q.work.first Q.work.last, Q.error F a b C σ u) ≤
      (2 * W + 2) * C * swept F (density t L 200 ∘ d.physical) a b l r := by
  have cf := smooth_component t L hp d
  have cm : Continuous (Q.mean F a) := continuous_wallMean _ _ fit.weight cf.continuous
  have cp : Continuous (Q.rawError F a σ) := (cm.sub continuous_const).abs
  have cg : Continuous (row F a b C) := row_cont fit.order
  have speed1 (p) : ‖d.sectionVelocity (speed t L δ) p‖ ≤ 1 :=
    (velocity_norm t L hp d p).trans (by linarith [Real.pi_le_four])
  have lr := fit.first.1.trans (fit.time.trans fit.last.2)
  have bound : (∫ u in Icc Q.work.first Q.work.last, row F a b C u) ≤
      C * swept F (density t L 200 ∘ d.physical) a b l r := by
    apply (setIntegral_mono_set cg.integrableOn_Icc
      (ae_of_all _ (fun _ => row_pos nc)) (Eventually.of_forall fit.sub)).trans_eq
    rw [row_integral lr, ← swept_multiple]
    rfl
  have patches : (∫ u in Icc Q.work.first Q.work.last, Q.M * Q.patch F a σ u) ≤
      C * swept F (density t L 200 ∘ d.physical) a b l r := by
    obtain ⟨_, _, slabs⟩ := fit.slabs
    refine le_trans (patch_loss slabs fit.left fit.right cp fit.weight.pos cg
      (fun _ => row_pos nc) ?_) bound
    intro m hm x hx y hy
    have sub := (included_mem hm).2.trans fit.sub
    apply (abs_abs_sub_abs_le_abs_sub ..).trans
    rw [sub_sub_sub_cancel_right, slab, row_integral (by linarith : m - 1 / 8 ≤ m + 1 / 8)]
    apply wall_mean_change F cv speed1 cf rate_cont grad fit.weight fit.order _ hx hy
    exact fun u hu => le_sub_iff_add_le'.mp (fit.room u (sub hu))
  have i := cg.integrableOn_Icc (a := Q.work.first) (b := Q.work.last) (μ := volume)
  have j := (fit.patch_cont (σ := σ) hp).integrableOn_Icc
    (a := Q.work.first) (b := Q.work.last) (μ := volume)
  rw [integral_const_mul] at patches
  unfold error
  rw [integral_add (i.const_mul 2) j, integral_const_mul]
  have pos : 0 ≤ ∫ u in Icc Q.work.first Q.work.last, Q.patch F a σ u :=
    integral_nonneg fun _ => abs_nonneg _
  linarith only [mul_le_mul_of_nonneg_right mass pos, patches,
    mul_le_mul_of_nonneg_left bound pw.le]

end WindowProfile

end SquarePacking.SquareCovering.Sharp
