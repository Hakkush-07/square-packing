module

public import SquarePacking.WastedSpace.SharpWaste.Spans.GridSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The accumulated secant with positive length on both spans

Only the directed gain reverses on the left span. The ordinary
integral of the secant excess uses the same sign in both cases.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

def spanInterval (L y : ℝ) (right : Bool) := uIcc y (remote L right)

theorem remote_order {L y : ℝ} (hy : y ∈ Icc 0 L) :
    remote L false ≤ y ∧ y ≤ remote L true :=
  ⟨(by norm_num : (-5 : ℝ) ≤ 0).trans hy.1,hy.2.trans (by change L ≤ L + 5; linarith)⟩

theorem directed_integral {L y : ℝ} (hy : y ∈ Icc 0 L) (right : Bool) (g : ℝ → ℝ) :
    (∫ t in y..remote L right, g t) =
      directed right (∫ t in spanInterval L y right, g t) := by
  obtain ⟨a,b⟩ := remote_order hy
  cases right with
  | false =>
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le a,
      spanInterval,uIcc_of_ge a,integral_Icc_eq_integral_Ioc]
    rfl
  | true =>
    rw [intervalIntegral.integral_of_le b,spanInterval,uIcc_of_le b,
      integral_Icc_eq_integral_Ioc]
    rfl

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

def gainAt (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (y z t : ℝ) := (Real.cos (pathAngle f y z t))⁻¹ - 1

theorem GridSource.integral (real : GridSource f)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (right : Bool) (sub : spanInterval L y right ⊆ Icc s r)
    {z : ℝ} (hz : OnGrid f y z) :
    IntegrableOn (gainAt f y z) (spanInterval L y right) ∧
    phaseGain f.flow y (remote L right) z =
      directed right (∫ t in spanInterval L y right, gainAt f y z t) := by
  let q := windowSource P.pinwheelCompletion δ d
  let l := f.flow.label (z,y)
  let g := fun t => q (f.flow.position t l,t)
  have c : Continuous g :=
    (window_source_regular (P.pinwheelCompletion_disjoint hl hl) hp hs d).1.continuous.comp
      ((f.flow.continuous_trajectory l).prodMk continuous_id')
  have eq : EqOn g (gainAt f y z) (spanInterval L y right) :=
    fun _ ht => real.source hz (sub ht)
  have eq' : g =ᵐ[volume.restrict (spanInterval L y right)] gainAt f y z :=
    (ae_restrict_mem measurableSet_uIcc).mono fun t ht => eq ht
  refine ⟨c.integrableOn_Icc.congr eq',?_⟩
  unfold phaseGain sourceIntegral
  rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..)
    (c.intervalIntegrable ..)]
  exact (directed_integral hy right g).trans
    (congrArg (directed right) (integral_congr_ae eq'))

end SquarePacking.WastedSpace.SharpWaste.Spans
