module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The portion of a section inside a transverse test

A primitive of the test function differentiates the two moving
walls. In particular the derivative of the signed comparison
field need never be evaluated on a lateral wall.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}

structure Cut (χ : ℝ → ℝ) : Prop where
  cont : Continuous χ
  range : ∀ x, χ x ∈ Icc 0 1

variable {χ : ℝ → ℝ}

def aperture (Q : Tube tile δ velField reading) (χ : ℝ → ℝ) (t : ℝ) :=
  ∫ x in Icc (Q.F.position t Q.a) (Q.F.position t Q.b), χ x

def endpoint (Q : Tube tile δ velField reading) (χ : ℝ → ℝ) (a t : ℝ) :=
  χ (Q.F.position t a) *
    Q.d.sectionVelocity velField (Q.F.position t a,t)

def wallRate (Q : Tube tile δ velField reading) (χ : ℝ → ℝ) (t : ℝ) :=
  endpoint Q χ Q.b t - endpoint Q χ Q.a t

def rate (Q : Tube tile δ velField reading) (R : Work) (χ : ℝ → ℝ) :=
  (Icc R.first R.last).indicator (fun t => |wallRate Q χ t|)

theorem Cut.derivative (c : Cut χ) (ab : Q.a ≤ Q.b) (t : ℝ) :
    HasDerivAt (aperture Q χ) (wallRate Q χ t) t := by
  let F (a u : ℝ) := ∫ x in (0 : ℝ)..Q.F.position u a, χ x
  have h (a) : HasDerivAt (F a) (endpoint Q χ a t) t :=
    (intervalIntegral.integral_hasDerivAt_right (c.cont.intervalIntegrable ..)
      c.cont.aestronglyMeasurable.stronglyMeasurableAtFilter c.cont.continuousAt).comp t
        (Q.F.velocity t a)
  have eq : aperture Q χ = F Q.b - F Q.a := by
    funext u
    rw [Pi.sub_apply,aperture]
    unfold F
    rw [intervalIntegral.integral_interval_sub_left
      (c.cont.intervalIntegrable ..) (c.cont.intervalIntegrable ..),
      intervalIntegral.integral_of_le ((Q.F.strictMono_position u).monotone ab),
      integral_Icc_eq_integral_Ioc]
  rw [eq]
  exact (h Q.b).sub (h Q.a)

theorem Cut.continuous (c : Cut χ) (ab : Q.a ≤ Q.b) :
    Continuous (aperture Q χ) :=
  continuous_iff_continuousAt.mpr fun t => (c.derivative ab t).continuousAt

theorem Cut.range_aperture (c : Cut χ) (ab : Q.a ≤ Q.b) (t : ℝ) :
    aperture Q χ t ∈ Icc 0 (Q.width t) := by
  have m := (Q.F.strictMono_position t).monotone ab
  refine ⟨integral_nonneg (fun x => (c.range x).1),?_⟩
  apply (integral_mono c.cont.integrableOn_Icc (continuous_const.integrableOn_Icc)
    (fun x => (c.range x).2)).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr m),
    smul_eq_mul,mul_one]
  rfl

theorem Cut.change_cont (c : Cut χ) (Q : Tube tile δ velField reading)
    (cv : Continuous (Q.d.sectionVelocity velField)) :
    Continuous (wallRate Q χ) := by
  have h (a) : Continuous (endpoint Q χ a) :=
    (c.cont.comp (Q.F.continuous_trajectory a)).mul
      (cv.comp ((Q.F.continuous_trajectory a).prodMk continuous_id'))
  exact (h _).sub (h _)

theorem rate_nn (Q : Tube tile δ velField reading) (R : Work) (χ : ℝ → ℝ) (t : ℝ) :
    0 ≤ rate Q R χ t := indicator_nonneg (fun _ _ => abs_nonneg _) _

theorem Cut.aperture_change (c : Cut χ) (ab : Q.a ≤ Q.b)
    (cv : Continuous (Q.d.sectionVelocity velField))
    {x y t s : ℝ} (hx : x ∈ Icc R.first R.last) (hy : y ∈ Icc R.first R.last)
    (xt : x ∈ uIcc t s) (yt : y ∈ uIcc t s) :
    |aperture Q χ x - aperture Q χ y| ≤ ∫ u in uIcc t s, rate Q R χ u := by
  have cc := c.change_cont Q cv
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => c.derivative ab u)
    (cc.intervalIntegrable (μ := volume) y x),← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp only [Real.norm_eq_abs]
  have sub : uIoc y x ⊆ uIcc t s ∩ Icc R.first R.last :=
    Ioc_subset_Icc_self.trans (subset_inter
      (Icc_subset_Icc (le_min yt.1 xt.1) (max_le yt.2 xt.2))
      (Icc_subset_Icc (le_min hy.1 hx.1) (max_le hy.2 hx.2)))
  rw [rate,setIntegral_indicator measurableSet_Icc]
  exact setIntegral_mono_set (cc.abs.integrableOn_Icc.mono_set inter_subset_right)
    (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall sub)

end SquarePacking.WastedSpace.SharpWaste.Spans
