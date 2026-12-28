module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StepFlux
public import SquarePacking.WastedSpace.SharpWaste.Gap.CleanPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Converting time in the exceptional region to a bound in initial flux -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {n : ℕ} {L p : ℝ} {P : Packing (Fin n) L L}
    {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s} {d : TransportDirection}
    {Q : Set Point} {bit : Point → ℝ} {a b l : ℝ}

def visitsAt (F : TransverseFlow v s) (Q : Set Point) (l : ℝ) :=
  {u | (F.position u l, u) ∈ Q}

def visitRate (F : TransverseFlow v s) (Q : Set Point) (l u : ℝ) :=
  ENNReal.ofReal (F.jacobian u l) * Q.indicator (fun _ => (1 : ℝ≥0∞)) (F.position u l, u)

def visitCost (F : TransverseFlow v s) (Q : Set Point) (l a b : ℝ) :=
  ∫⁻ u in uIoc a b, visitRate F Q l u

/-- If at least half a time unit is bad, charge the initial Jacobian
to the bad area with a single additive distortion error. -/
theorem dirty_flight (hv : ContDiff ℝ 1 v) (mq : MeasurableSet Q)
    (long : ENNReal.ofReal (1 / 2) ≤ volume (visitsAt F Q l ∩ uIcc a b)) :
    ENNReal.ofReal (F.jacobian a l) ≤
      2 * visitCost F Q l a b + stepFlux F l a b := by
  let S := visitsAt F Q l ∩ uIcc a b
  let m := ENNReal.ofReal (F.jacobian a l) - stepFlux F l a b
  have ms : MeasurableSet S :=
    (((F.continuous_trajectory l).prodMk continuous_id').measurable mq).inter measurableSet_uIcc
  have low : m * ENNReal.ofReal (1 / 2) ≤ visitCost F Q l a b := by
    refine (mul_le_mul_right long m).trans ?_
    rw [← setLIntegral_const,visitCost,uIoc,restrict_Ioc_eq_restrict_Icc]
    apply le_trans _ (lintegral_mono_set (show S ⊆ uIcc a b from inter_subset_right))
    apply setLIntegral_mono' ms
    intro u hu
    unfold visitRate
    rw [indicator_of_mem (show (F.position u l, u) ∈ Q from hu.1),mul_one]
    exact tsub_le_iff_right.mpr (step_jacobian hv left_mem_uIcc hu.2)
  have unit : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [← tsub_le_iff_right]
  calc
    m = 2 * (m * ENNReal.ofReal (1 / 2)) := by rw [mul_left_comm,unit,mul_one]
    _ ≤ _ := mul_le_mul_right low _

theorem CleanBits.trajectory (clean : CleanBits P d p Q bit) (slow : ∀ z, |v z| ≤ 1 / 2)
    (small : volume (visitsAt F Q l ∩ uIcc a b) < ENNReal.ofReal (1 / 2))
    (ca : (F.position a l, a) ∉ Q) {u : ℝ} (hu : u ∈ uIcc a b)
    (cu : (F.position u l, u) ∉ Q) : bit (F.position u l, u) = bit (F.position a l, a) := by
  refine clean_path (f := fun t => bit (F.position t l, t)) ?_ small ca hu cu
  intro x hx y hy near
  apply clean.same _ hx _ hy
  have vel := (F.lipschitz_trajectory (L := 1)
    (fun z => (Real.norm_eq_abs _).trans_le ((slow z).trans (by norm_num))) l).dist_le_mul y x
  simp only [Prod.dist_eq,max_le_iff,Real.dist_eq,NNReal.coe_one,one_mul] at vel ⊢
  exact ⟨vel.trans near,near⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
