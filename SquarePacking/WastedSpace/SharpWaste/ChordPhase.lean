module

public import SquarePacking.WastedSpace.SharpWaste.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subtracting the continuous drift of a tile phase

The accumulated vertical derivative of the intrinsic coordinate is
the cosine times chord length. Subtracting the coordinate itself leaves
a step function whose phase changes only on the lateral projection.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Intrinsic forward coordinate, with zero outside the open tile. -/
def tileForward (q : UnitSquare) : Point → ℝ :=
  q.openTile.indicator fun p => (q.coord p).2 + 1 / 2

/-- The ordinary derivative away from the two ends of each chord. -/
def forwardRate (q : UnitSquare) : Point → ℝ :=
  q.openTile.indicator fun _ => Real.cos q.angle

theorem measurable_tileForward (q : UnitSquare) : Measurable (tileForward q) :=
  (q.continuous_coord.snd.measurable.add measurable_const).indicator
    q.isOpen_openTile.measurableSet

theorem measurable_forwardRate (q : UnitSquare) : Measurable (forwardRate q) :=
  measurable_const.indicator q.isOpen_openTile.measurableSet

theorem rate_section (q : UnitSquare) (x : ℝ) :
    (fun y => forwardRate q (x, y)) = (chord q x).indicator (fun _ => Real.cos q.angle) := by
  ext y
  by_cases h : (x, y) ∈ q.openTile <;> simp [forwardRate, chord, h]

theorem integrable_rate_section (q : UnitSquare) (x : ℝ) :
    Integrable fun y => forwardRate q (x, y) := by
  rw [rate_section, integrable_indicator_iff (isOpen_chord q x).measurableSet]
  exact (integrableOn_const measure_Icc_lt_top.ne).mono_set (chord_subset q x)

/-- Integrated forward rate up to height `t`. -/
def accrued (q : UnitSquare) (x t : ℝ) : ℝ := ∫ y in Iic t, forwardRate q (x, y)

theorem accrued_sub (q : UnitSquare) (x : ℝ) {u v : ℝ} (huv : u ≤ v) :
    accrued q x v - accrued q x u = ∫ y in Ioc u v, forwardRate q (x, y) := by
  rw [accrued, accrued, ← setIntegral_sdiff measurableSet_Iic
    (integrable_rate_section q x).integrableOn (Iic_subset_Iic.mpr huv), Iic_sdiff_Iic]

def chordResidual (q : UnitSquare) (x t : ℝ) : ℝ :=
  accrued q x t - tileForward q (x, t)

private theorem accrued_formula {q : UnitSquare} {x a b : ℝ} (eq : chord q x = Ioo a b)
    (t : ℝ) : accrued q x t = max (min b t - a) 0 * Real.cos q.angle := by
  unfold accrued
  rw [rate_section, setIntegral_indicator (isOpen_chord q x).measurableSet, eq, inter_comm,
    setIntegral_congr_set (show Ioo a b ∩ Iic t =ᵐ[volume] Ioc a b ∩ Iic t from
      Ioo_ae_eq_Ioc.inter (Filter.EventuallyEqSet.rfl)), Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul]

/-- Exact values before, inside and after a chord. The conventions also cover
a partition point equal to an endpoint. -/
theorem chordResidual_eq {q : UnitSquare} {x a b : ℝ} (hab : a < b)
    (eq : chord q x = Ioo a b) (t : ℝ) :
    let f := fun y => (q.coord (x, y)).2 + 1 / 2
    chordResidual q x t = if t ≤ a then 0 else if t < b then -f a else f b - f a := by
  intro f
  have mem : (x, t) ∈ q.openTile ↔ t ∈ Ioo a b := by change t ∈ chord q x ↔ _; rw [eq]
  rw [chordResidual, accrued_formula eq, tileForward]
  split_ifs with ha hb
  · rw [indicator_of_notMem (mt mem.mp (fun h => ha.not_gt h.1)), sub_zero,
      max_eq_right (by linarith [min_le_right b t]), zero_mul]
  · rw [indicator_of_mem (mem.mpr ⟨lt_of_not_ge ha, hb⟩), min_eq_right hb.le,
      max_eq_left (by linarith)]
    simp only [f, UnitSquare.coord]
    ring
  · rw [indicator_of_notMem (mt mem.mp (fun h => hb h.2)), sub_zero,
      min_eq_left (le_of_not_gt hb), max_eq_left (by linarith)]
    simp only [f, UnitSquare.coord]
    ring

private theorem grid_end {v : ℝ} (hv : v = 0 ∨ v = 1) :
    gridPhase v = 1 ∧ gridPhase (-v) = 1 := by
  rcases hv with rfl | rfl
  · simp
  · have h := gridPhase_sub_one 1
    have k := gridPhase_sub_one 0
    simpa using And.intro h.symm k

theorem residual_of_empty {q : UnitSquare} {x : ℝ} (h : ¬ (chord q x).Nonempty)
    (t : ℝ) : chordResidual q x t = 0 := by
  have out : (x, t) ∉ q.openTile := fun ht => h ⟨t, ht⟩
  simp [chordResidual, accrued, rate_section, not_nonempty_iff_eq_empty.mp h,
    tileForward, indicator_of_notMem out]

theorem residual_off_shadow {q : UnitSquare} {x : ℝ} (hx : x ∉ sideShadow q)
    (t : ℝ) : gridPhase (chordResidual q x t) = 1 := by
  by_cases h : (chord q x).Nonempty
  · obtain ⟨a, b, hab, eq, ha, hb⟩ := chord_endpoints h
    have l := grid_end (chord_end_coord hx ha (by simp [eq]))
    have r := grid_end (chord_end_coord hx hb (by simp [eq]))
    rw [chordResidual_eq hab eq]
    dsimp only
    split_ifs
    · exact gridPhase_zero
    · exact l.2
    · rw [sub_eq_add_neg, gridPhase_add, r.1, l.2, one_mul]
  · rw [residual_of_empty h, gridPhase_zero]

end SquarePacking.WastedSpace.SharpWaste
