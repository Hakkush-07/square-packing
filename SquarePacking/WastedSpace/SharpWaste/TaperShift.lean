module

public import SquarePacking.WastedSpace.SharpWaste.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving the energy weight in physical space

Compare the tent with the same tent applied to the smoothed distance
from the upright orientation. This works at every scale down to zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {n : ℕ} {L : ℝ}

theorem integrable_taper (P : Packing (Fin n) L L) (u : ℝ) : Integrable (taper P u) :=
  P.integrable_weightDensity _

theorem measurable_taper (P : Packing (Fin n) L L) (u : ℝ) : Measurable (taper P u) :=
  P.measurable_weightDensity _

theorem integrable_shift {f : Point → ℝ} (hi : Integrable f) (d : Point) :
    Integrable (fun z => f (z + d)) := by
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact ((measurePreserving_add_right volume d).integrable_comp hi.aestronglyMeasurable).mpr hi

private theorem taper_comparison (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (f w : Point → ℝ) (nw : ∀ p, 0 ≤ w p)
    (cmp : ∀ p i, p ∈ (P.pinwheelCompletion i).closedTile →
      |f p - (P.pinwheelCompletion i).inclination| ≤ w p) (z : Point) :
    |taper P u z - tent u (f z) ^ 2| ≤
      8 * u * w z + (gaps P.pinwheelCompletion).indicator (fun _ => 16) z := by
  by_cases hz : z ∈ gaps P.pinwheelCompletion
  · have miss (i) : z ∉ (P.tile i).openTile := fun hi =>
      hz (mem_iUnion.mpr ⟨.inl i, hi⟩)
    rw [indicator_of_mem hz, taper, P.weightDensity_of_outside _ miss, zero_sub, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
    obtain ⟨a, b⟩ := tent_bounds hu.le (f z)
    have le := pow_le_pow_left₀ a (b.trans (by linarith : 4 * u ≤ 4)) 2
    linarith only [le, mul_nonneg (by positivity : 0 ≤ 8 * u) (nw z)]
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hz)
    rw [indicator_of_notMem hz, add_zero, abs_sub_comm, taper_on_completion P hl hu.le hi]
    exact (tent_sq_diff hu.le _ _).trans (mul_le_mul_of_nonneg_left
      (cmp z i ((P.pinwheelCompletion i).openTile_subset_closedTile hi)) (by positivity))

theorem taper_translation :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {u : ℝ}, 0 < u → u ≤ 1 → ∀ d : Point, ‖d‖ ≤ 100 / u →
        (∫ z, |taper P u z - taper P u (z + d)|) ≤ C * P.waste := by
  obtain ⟨A, ha, est⟩ := exists_angleAverage_bound.{0}
  let B := (diskArea 10).toReal
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨816 * A * B + 32, by positivity, ?_⟩
  intro n L P hl u hu hu' d hd
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let tile := P.pinwheelCompletion
  let G := gaps tile
  let w := fun z => A * wasteAt tile z
  let f := angleAverage tile 0 0
  have hE := P.waste_nonneg hl hl
  have hv := P.volume_pinwheelCompletion_uncovered hl
  have hv' := volume_pinwheel_gaps P hl
  obtain ⟨iw, mass⟩ := integral_wasteAt tile (hv.trans_ne ENNReal.ofReal_ne_top)
  rw [hv, ENNReal.toReal_ofReal hE] at mass
  have iw' : Integrable w := iw.const_mul A
  have sum : ∫ p, w p = A * (B * P.waste) := by unfold w B; rw [integral_const_mul, mass]
  have dis := P.pinwheelCompletion_disjoint hl hl
  have h0 : (0 : ℝ) ∈ Icc 0 (Real.pi / 4) := ⟨le_rfl, by positivity⟩
  have st := est tile dis 0 h0
  obtain ⟨ig, grad⟩ := displacement (smooth_angleAverage dis 0 h0) iw' (fun z => (st z).1) d
  let D := fun z => 8 * u * w z + G.indicator (fun _ => (16 : ℝ)) z
  have ip : IntegrableOn (fun _ => (16 : ℝ)) G :=
    integrableOn_const (hv'.trans_ne ENNReal.ofReal_ne_top)
  have ii := ip.integrable_indicator (measurable_gaps tile)
  have iD : Integrable D := (iw'.const_mul _).add ii
  have cost : (∫ z, D z) = 8 * u * (A * (B * P.waste)) + P.waste * 16 := by
    unfold D
    rw [integral_add (iw'.const_mul _) ii, integral_const_mul, sum,
      integral_indicator (measurable_gaps tile), setIntegral_const, smul_eq_mul,
      measureReal_def, hv', ENNReal.toReal_ofReal hE]
  have cmp := taper_comparison P hl hu hu' f w
    (fun z => mul_nonneg ha.le (wasteAt_nonneg tile z)) (fun z i hi => by
      simpa only [angleWeight, sub_zero, ← UnitSquare.inclination_eq_orientationDist]
        using (st z).2 i hi)
  let g := fun z => |f z - f (z + d)|
  change Integrable g at ig
  change (∫ z, g z) ≤ ‖d‖ * ∫ p, w p at grad
  rw [sum] at grad
  have ix := integrable_taper P u
  apply (integral_mono (ix.sub (integrable_shift ix d)).abs
    ((iD.add (ig.const_mul (8 * u))).add (integrable_shift iD d)) (fun z =>
      (abs_sub_le _ (tent u (f (z + d)) ^ 2) _).trans (add_le_add
        ((abs_sub_le _ (tent u (f z) ^ 2) _).trans (add_le_add (cmp z) (tent_sq_diff hu.le _ _)))
        (by rw [abs_sub_comm]; exact cmp (z + d))))).trans
  simp only [Pi.add_apply]
  have i : Integrable (fun z => D z + 8 * u * g z) := iD.add (ig.const_mul _)
  rw [integral_add i (integrable_shift iD d),
    integral_add iD (ig.const_mul _), integral_const_mul, integral_add_right_eq_self, cost]
  have scale := (le_div_iff₀ hu).mp hd
  have pos : 0 ≤ A * (B * P.waste) := by positivity
  linarith only [mul_le_mul_of_nonneg_left grad hu.le, mul_le_mul_of_nonneg_right scale pos,
    mul_le_mul_of_nonneg_right hu' pos]

end SquarePacking.WastedSpace.SharpWaste
