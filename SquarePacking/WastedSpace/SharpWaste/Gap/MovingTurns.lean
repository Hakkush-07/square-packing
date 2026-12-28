module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafCoordinates
public import SquarePacking.Transport.PredictedLift
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Differentiating accumulated turns with two moving ends -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

private theorem endpoint_derivative (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 g)
    {a : ℝ → ℝ} {y u : ℝ} (da : HasDerivAt a u y) :
    HasDerivAt (fun z => F.rateIntegral g (a z) z)
      (u * g (F.sectionPath y (a y)) + F.rateLabelDerivative g (a y) y) y := by
  have path : Continuous (fun p : Point => g (F.position p.1 p.2,p.1)) :=
    hg.continuous.comp (F.continuous_position.prodMk continuous_fst)
  have hD := hasStrictFDerivAt_uncurry_coprod (u := (a y,y)) (f := F.rateIntegral g)
    (f₁ := fun t l => ContinuousLinearMap.toSpanSingleton ℝ (g (F.position t l,t)))
    (f₂ := fun t l => ContinuousLinearMap.toSpanSingleton ℝ (F.rateLabelDerivative g t l))
    (.of_forall fun z => (F.hasDerivAt_rateIntegral_time hg.continuous z.1 z.2).hasFDerivAt)
    (.of_forall fun z => (F.hasDerivAt_rateIntegral_label hv hg z.1 z.2).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE.continuous.comp path).continuousAt)
    ((ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      (F.continuous_rateLabelDerivative hv hg)).continuousAt)
  have path' : HasDerivAt (fun z => (a z,z)) (u,1) y :=
    HasDerivAt.prodMk da (hasDerivAt_id' y)
  have h := hD.hasFDerivAt.comp_hasDerivAt (f := fun z => (a z,z)) y path'
  change HasDerivAt (fun z => F.rateIntegral g (a z) z)
    (u * g (F.sectionPath y (a y)) + 1 * F.rateLabelDerivative g (a y) y) y at h
  rwa [one_mul] at h

def innerTurns (F : TransverseFlow v s) (g : Point → ℝ) (y a b : ℝ) :=
  F.rateLabelDerivative g b y - F.rateLabelDerivative g a y

def turnDerivative (F : TransverseFlow v s) (g : Point → ℝ) (y a b u z : ℝ) :=
  innerTurns F g y a b + z * g (F.sectionPath y b) - u * g (F.sectionPath y a)

/-- In entering coordinates the two end terms use the derivatives of
the corresponding crossing times. The time integral is signed. -/
theorem moving_turns (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 g)
    {a b : ℝ → ℝ} {y u z : ℝ} (da : HasDerivAt a u y) (db : HasDerivAt b z y) :
    HasDerivAt (fun l => flightTurns F g l (a l) (b l))
      (turnDerivative F g y (a y) (b y) u z) y := by
  have eq : (fun l => flightTurns F g l (a l) (b l)) =
      fun l => F.rateIntegral g (b l) l - F.rateIntegral g (a l) l := by
    funext l
    have c := hg.continuous.comp (F.continuous_sectionPath l)
    apply eq_sub_of_add_eq'
    exact intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable s (a l)) (c.intervalIntegrable (a l) (b l))
  rw [eq]
  convert (endpoint_derivative (F := F) hv hg db).sub
    (endpoint_derivative (F := F) hv hg da) using 1
  unfold turnDerivative innerTurns
  ring

theorem inner_formula (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 g)
    (y a b : ℝ) :
    innerTurns F g y a b =
      ∫ t in a..b, transverseDerivative g (F.sectionPath y t) * F.jacobian t y := by
  have c := ((continuous_transverseDerivative hg).comp (F.continuous_sectionPath y)).mul
    ((F.continuous_jacobian hv).comp (continuous_id'.prodMk (continuous_const (y := y))))
  symm
  apply eq_sub_of_add_eq'
  exact intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable s a) (c.intervalIntegrable a b)

end SquarePacking.WastedSpace.SharpWaste.Gap
