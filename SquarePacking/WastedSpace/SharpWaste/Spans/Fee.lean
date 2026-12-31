module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The total error for one of the two displacements

The mask derivative multiplies the maximum section mass. Only
the boundary term needs a bound on the length of the mask.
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
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ velField reading} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}

def mass (f : ℝ → ℝ) := ∫⁻ t, ENNReal.ofReal (f t)

def tail (Z K A : ℝ) (v : Point → ℝ) (ψ g : ℝ → ℝ) :=
  ENNReal.ofReal Z * mass g + ENNReal.ofReal K * (∫⁻ t, lineFlux v t) +
    ENNReal.ofReal K * ENNReal.ofReal (A * 2) * mass ψ

def SectionBound (S : Finset α) (T : α → Tube tile δ velField reading) (U : α → Work) (Z : ℝ) :=
  ∀ t, (∑ i ∈ S, sectionSignal (T i) (U i) t) ≤ Z

variable {Z : ℝ}

theorem Pieces.payment (p : Pieces S T U d K)
    (hv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (na : 0 ≤ A) (vel : ∀ z, |d.sectionVelocity velField z| ≤ A)
    (c : Gate χ) (a : Mask ψ g) (nk : 0 ≤ K)
    (bound : SectionBound S T U Z) (h t : ℝ) :
    (∑ i ∈ S, pay (T i) (U i) χ ψ g K h t) ≤
      ENNReal.ofReal Z * sweep volume (fun u => ENNReal.ofReal (g u)) h t +
      ENNReal.ofReal K * sweep volume (lineFlux (d.sectionVelocity velField)) h t +
      ENNReal.ofReal K * ENNReal.ofReal (A * 2) * ENNReal.ofReal |h| * ENNReal.ofReal (ψ t) := by
  let H := lineFlux (d.sectionVelocity velField)
  have cost : (∑ i ∈ S, sweep volume (fun u => ENNReal.ofReal (rate (T i) (U i) χ u)) h t)
      ≤ sweep volume H h t + ENNReal.ofReal (A * 2) * ENNReal.ofReal |h| := by
    unfold sweep
    rw [← lintegral_finsetSum S (fun i hi => ((p.data i hi).rate_m c.toCut).ennreal_ofReal)]
    apply (lintegral_mono (fun u => p.rates hv na vel c u)).trans
    rw [lintegral_add_left (flux_measurable hv), setLIntegral_const,Real.volume_interval,
      add_sub_cancel_left]
  unfold pay
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i hi => (p.data i hi).signal_nn t),
    ENNReal.ofReal_mul nk,add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (bound t)) bot_le) ?_
  apply (mul_le_mul_of_nonneg_left cost bot_le).trans
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right bot_le ((ENNReal.ofReal_le_ofReal (a.range t).2).trans_eq
        ENNReal.ofReal_one)) bot_le
  exact le_of_eq (by ac_rfl)

theorem Pieces.total_payment (p : Pieces S T U d K)
    (hv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (na : 0 ≤ A) (vel : ∀ z, |d.sectionVelocity velField z| ≤ A)
    (c : Gate χ) (a : Mask ψ g) (mg : Measurable g) (nk : 0 ≤ K)
    (bound : SectionBound S T U Z) (h : ℝ) :
    (∑ i ∈ S, ∫⁻ t, pay (T i) (U i) χ ψ g K h t) ≤
      ENNReal.ofReal |h| * tail Z K A (d.sectionVelocity velField) ψ g := by
  rw [← lintegral_finsetSum S (fun i hi => (p.data i hi).pay_m c.toCut a mg h)]
  apply (lintegral_mono (p.payment hv na vel c a nk bound h)).trans
  have mg' := sweep_measurable (μ := volume) mg.ennreal_ofReal h
  have mf := sweep_measurable (μ := volume) (flux_measurable hv) h
  rw [lintegral_add_right _ (g := fun t => _ * ENNReal.ofReal (ψ t))
      (measurable_const.mul a.cont.measurable.ennreal_ofReal),
    lintegral_add_left (f := fun t => _ * sweep volume _ h t) (measurable_const.mul mg'),
    lintegral_const_mul _ mg',lintegral_const_mul _ mf,
    lintegral_const_mul _ a.cont.measurable.ennreal_ofReal,
    sweep_integral mg.ennreal_ofReal,sweep_integral (flux_measurable hv),tail,mass,mass]
  exact le_of_eq (by rw [mul_add,mul_add]; ac_rfl)

end SquarePacking.WastedSpace.SharpWaste.Spans
