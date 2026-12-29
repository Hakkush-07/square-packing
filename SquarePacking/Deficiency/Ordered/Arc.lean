module

public import SquarePacking.Deficiency.Ordered.Sawtooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arcs with signed travel

Both endpoints count as hits. Rotate the period of integration to start
at the left end of a lift. Within this period, the projected arc can only
lose mass compared with the full interval, even for multiple turns.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Ordered

structure Arc where
  start : ℝ
  travel : ℝ
  tilt : ℝ

def Arc.finish (a : Arc) := a.start + a.travel

/-- The periodic set of cuts that meet a given closed interval. -/
def projected (l r : ℝ) := {z : ℝ | ∃ m : ℤ, z + (m : ℝ) ∈ Icc l r}

def Arc.cuts (a : Arc) := projected (min a.start a.finish) (max a.start a.finish)

def unitPeriod : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsFiniteMeasure unitPeriod := by
  unfold unitPeriod
  infer_instance

theorem measurable_projected (l r : ℝ) : MeasurableSet (projected l r) := by
  rw [projected, ofPred_exists]
  exact MeasurableSet.iUnion fun m =>
    measurableSet_Icc.preimage (measurable_id'.add_const (m : ℝ))

theorem Arc.measurable_cuts (a : Arc) : MeasurableSet a.cuts := measurable_projected _ _

private theorem projected_shift (z l r : ℝ) :
    z + 1 ∈ projected l r ↔ z ∈ projected l r := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [Int.cast_add, Int.cast_one, add_comm (m : ℝ), ← add_assoc]; exact hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m - 1, by rw [Int.cast_sub, Int.cast_one, add_assoc, add_sub_cancel]; exact hm⟩

theorem projected_integral (l r : ℝ) {h : ℝ → ℝ} (hc : Continuous h)
    (hn : ∀ x, 0 ≤ h x) (hp : Function.Periodic h 1) :
    (∫ z, (projected l r).indicator h z ∂unitPeriod) ≤ ∫ z in Icc l r, h z := by
  have per : Function.Periodic ((projected l r).indicator h) 1 := by
    intro z
    by_cases hz : z ∈ projected l r
    · rw [indicator_of_mem ((projected_shift z l r).mpr hz), indicator_of_mem hz, hp z]
    · rw [indicator_of_notMem (mt (projected_shift z l r).mp hz), indicator_of_notMem hz]
  have e := per.intervalIntegral_add_eq 0 l
  rw [zero_add, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith : l ≤ l + 1),
    integral_Ioc_eq_integral_Ioo (x := l), integral_indicator (measurable_projected l r)
      (μ := volume.restrict (Ioo l (l + 1))),
    Measure.restrict_restrict (measurable_projected l r)] at e
  rw [unitPeriod, e]
  apply setIntegral_mono_set hc.integrableOn_Icc (ae_of_all _ hn)
  apply Filter.Eventually.of_forall
  rintro z ⟨⟨m, hm, hr⟩, hl, hz⟩
  have h0 : 0 ≤ m := by
    by_contra! h
    have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith
  exact ⟨hl.le, by linarith [show 0 ≤ (m : ℝ) by exact_mod_cast h0]⟩

theorem projected_width {l r : ℝ} (hle : l ≤ r) :
    unitPeriod.real (projected l r) ≤ r - l := by
  rw [← integral_indicator_one (measurable_projected l r)]
  refine (projected_integral l r (h := 1) continuous_const (fun _ => zero_le_one)
    (fun _ => rfl)).trans ?_
  simp only [Pi.one_apply, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hle), smul_eq_mul, mul_one, le_refl]

theorem Arc.width (a : Arc) : unitPeriod.real a.cuts ≤ |a.travel| := by
  refine (projected_width (min_le_max (a := a.start) (b := a.finish))).trans ?_
  rw [max_sub_min_eq_abs, finish, add_sub_cancel_left]

private theorem crosses {p q z : ℝ} (h : ⌊p - z⌋ < ⌊q - z⌋) :
    z + ⌊q - z⌋ ∈ Icc p q := by
  have : p - z < (⌊q - z⌋ : ℝ) := lt_of_not_ge fun h' => h.not_ge (Int.le_floor.mpr h')
  exact ⟨by linarith, by linarith [Int.floor_le (q - z)]⟩

/-- Off the closed arc the sawtooth has no jump along the lift. -/
theorem Arc.saw_travel (a : Arc) {z : ℝ} (hm : z ∉ a.cuts) :
    saw z a.finish - saw z a.start = a.travel := by
  have he : ⌊a.finish - z⌋ = ⌊a.start - z⌋ := by
    rcases lt_trichotomy ⌊a.finish - z⌋ ⌊a.start - z⌋ with h | h | h
    · exact (hm ⟨_, (min_le_right _ _).trans (crosses h).1,
        (crosses h).2.trans (le_max_left _ _)⟩).elim
    · exact h
    · exact (hm ⟨_, (min_le_left _ _).trans (crosses h).1,
        (crosses h).2.trans (le_max_right _ _)⟩).elim
  rw [saw, saw, Int.fract, Int.fract, he, finish]
  ring

end SquarePacking.Deficiency.Ordered
