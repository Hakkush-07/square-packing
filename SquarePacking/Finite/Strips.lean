module

public import SquarePacking.Finite.TileBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating disjoint signed trapezoids

The small-angle wall estimates and the six-deletion replay use the same area comparison.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite

structure Strip where
  a : ℝ
  b : ℝ
  slope : ℝ
  intercept : ℝ

def Strip.width (r : Strip) (y : ℝ) := r.slope * y + r.intercept

def Strip.area (r : Strip) := (r.b - r.a) * (r.width r.a + r.width r.b) / 2

def Strip.fits (r : Strip) (S : Set Point) : Prop :=
  r.a ≤ r.b ∧ ∀ y ∈ Icc r.a r.b, ∃ l : ℝ, ∀ x ∈ Icc l (l + r.width y), (x, y) ∈ S

private theorem Strip.integral (r : Strip) (h : r.a ≤ r.b) :
    (∫ y in Ioc r.a r.b, r.width y) = r.area := by
  rw [← intervalIntegral.integral_of_le h]
  unfold area width
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem Strip.bound {r : Strip} {S : Set Point} (h : r.fits S) (hm : MeasurableSet S)
    (hf : volume S ≠ ⊤) :
    r.area ≤ volume.real (S ∩ Prod.snd ⁻¹' Ioc r.a r.b) := by
  let U := S ∩ Prod.snd ⁻¹' Ioc r.a r.b
  have fin : volume U ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  have meas : MeasurableSet U := hm.inter (measurable_snd measurableSet_Ioc)
  have hc : Continuous r.width := by unfold width; fun_prop
  let w := fun y => max (r.width y) 0
  have hw : IntegrableOn w (Ioc r.a r.b) := (hc.max continuous_const).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have le : r.area ≤ ∫ y in Ioc r.a r.b, w y := by
    rw [← r.integral h.1]
    exact integral_mono (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hw (fun _ => le_max_left ..)
  apply le.trans
  apply (ENNReal.ofReal_le_iff_le_toReal fin).mp
  rw [ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall fun _ => le_max_right ..),
    Measure.volume_eq_prod, Measure.prod_apply_symm meas]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioc r.a r.b) _)
  refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
  obtain ⟨l, hl⟩ := h.2 y (Ioc_subset_Icc_self hy)
  have sub : Icc l (l + r.width y) ⊆ (fun x => (x, y)) ⁻¹' U := fun x hx => ⟨hl x hx, hy⟩
  refine le_trans ?_ (measure_mono sub)
  simp [Real.volume_Icc, w, ENNReal.ofReal_max]

theorem Strip.sum_bound {T : Set Point} (ct : IsCompact T) {n : ℕ} (R : Fin n → Strip)
    (disj : Pairwise fun i j => Disjoint (Ioc (R i).a (R i).b) (Ioc (R j).a (R j).b))
    (fit : ∀ i, (R i).fits T) : ∑ i, (R i).area ≤ volume.real T := by
  have mt := ct.measurableSet
  have ft := ct.measure_lt_top (μ := volume)
  let U (i : Fin n) := T ∩ Prod.snd ⁻¹' Ioc (R i).a (R i).b
  have sub (i) : U i ⊆ T := inter_subset_left
  have hd : Pairwise fun i j => Disjoint (U i) (U j) := fun _ _ hij =>
    disjoint_left.mpr fun _ hi hj => disjoint_left.mp (disj hij) hi.2 hj.2
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => Strip.bound (fit i) mt ft.ne).trans ?_
  change ∑ i, volume.real (U i) ≤ volume.real T
  rw [← measureReal_iUnion_fintype hd (fun _ => mt.inter (measurable_snd measurableSet_Ioc))
    (fun i => measure_ne_top_of_subset (sub i) ft.ne)]
  exact measureReal_mono (iUnion_subset sub) ft.ne

end SquarePacking.Finite
