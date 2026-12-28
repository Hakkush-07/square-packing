module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightSign
public import SquarePacking.WastedSpace.SharpWaste.Gap.Landing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flights through the common cut
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h y : ℝ} {F : TransverseFlow v s}

theorem speed_line {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L} {d : TransportDirection}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ))) (x t : ℝ) :
    let v := d.sectionVelocity (capVelocity P.pinwheelCompletion δ)
    ENNReal.ofReal |v (x, t)| ≤ lineFlux v t := by
  intro v
  let u := min (-1) x
  have start : v (u,t) = 0 := outside_velocity hl hp hs (.inl (min_le_left ..)) t
  have key := section_variation (f := v) hv t (show x ∈ Icc u x from ⟨min_le_right ..,le_rfl⟩)
  rw [start,sub_zero] at key
  have cont : Continuous (fun r => |transverseDerivative v (r,t)|) :=
    (continuous_transverseDerivative hv).abs.comp (continuous_id'.prodMk continuous_const)
  apply (ENNReal.ofReal_le_ofReal key).trans
  rw [ofReal_integral_eq_lintegral_ofReal cont.integrableOn_Icc
    (ae_of_all _ fun _ => abs_nonneg _)]
  exact setLIntegral_le_lintegral ..

/-- A crossing can only start within the integral of the line flux
over this flight. Using a global displacement bound here would lose
a factor equal to the board length. -/
def cutZone (v : Point → ℝ) (h y : ℝ) : Set Point :=
  {z | ENNReal.ofReal |z.1 - y| ≤ sweep volume (lineFlux v) h z.2}

theorem cutZone_measurable (hv : ContDiff ℝ 1 v) (h y : ℝ) :
    MeasurableSet (cutZone v h y) :=
  measurableSet_le (measurable_fst.sub_const y).norm.ennreal_ofReal
    ((sweep_measurable (μ := volume) (flux_measurable hv) h).comp measurable_snd)

theorem cutZone_travel (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (z : Point) (cross : |(arrival F 0 z).1 - y| ≤
      |(arrival F h z).1 - (arrival F 0 z).1|) : arrival F 0 z ∈ cutZone v h y := by
  let b := fun t => v (F.position t z.2,t)
  have cb : Continuous b := hv.continuous.comp ((F.continuous_trajectory z.2).prodMk continuous_id')
  have der : ∀ t, HasDerivAt (fun a => F.position a z.2) (b t) t := fun t => F.velocity t z.2
  simp only [arrival,add_zero] at cross
  simp only [cutZone,mem_ofPred_eq,arrival,add_zero]
  exact (ENNReal.ofReal_le_ofReal cross).trans ((Spans.displacement cb der z.1 (z.1+h)).trans
    (lintegral_mono fun t => speed _ _))

theorem cutZone_area (hv : ContDiff ℝ 1 v) (h y : ℝ) :
    volume (cutZone v h y) ≤ 2 * (ENNReal.ofReal |h| * ∫⁻ t, lineFlux v t) := by
  let Z := cutZone v h y
  let S := sweep volume (lineFlux v) h
  have m : MeasurableSet Z := cutZone_measurable hv h y
  have ms : Measurable S := sweep_measurable (flux_measurable hv) h
  let g := Z.indicator (fun _ => (1 : ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator m
  have eq : volume (cutZone v h y) = ∫⁻ z, g z := by
    unfold g
    rw [lintegral_indicator m,setLIntegral_const,one_mul]
  rw [eq,Measure.volume_eq_prod,lintegral_prod_symm _ mg.aemeasurable,
    ← sweep_integral (μ := volume) (flux_measurable hv) h,← lintegral_const_mul _ ms]
  apply lintegral_mono
  intro t
  by_cases inf : S t = ∞
  · simp [inf]
  let I := Icc (y - (S t).toReal) (y + (S t).toReal)
  have cap : (∫⁻ a, I.indicator (fun _ => (1 : ℝ≥0∞)) a) = 2 * S t := by
    unfold I
    rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,one_mul,volume_Icc,
      show y + (S t).toReal - (y - (S t).toReal) = (S t).toReal + (S t).toReal by ring,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal inf,two_mul]
  apply le_trans _ cap.le
  apply lintegral_mono
  intro a
  by_cases hit : (a,t) ∈ Z
  · have key : ENNReal.ofReal |a-y| ≤ S t := hit
    have lo := abs_le.mp ((ENNReal.ofReal_le_iff_le_toReal inf).mp key)
    have mem : a ∈ I := ⟨by linarith [lo.1],by linarith [lo.2]⟩
    simp [g,hit,mem]
  simp [g,hit]

end SquarePacking.WastedSpace.SharpWaste.Gap
