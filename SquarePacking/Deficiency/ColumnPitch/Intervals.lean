module

public import SquarePacking.Geometry.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A phase from disjoint unit intervals

Between any two left endpoints the covered length is an integer.
The missing length controls the phase error for every pair, regardless
of the number of intervening intervals. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

variable {ι : Type*} {S : Finset ι} {a : ι → ℝ} {l u g : ℝ}

def unit (a : ℝ) := Ioo a (a + 1)

def missing (S : Finset ι) (a : ι → ℝ) (l u : ℝ) :=
  Icc l u \ ⋃ i ∈ S, unit (a i)

structure Line (S : Finset ι) (a : ι → ℝ) (l u g : ℝ) : Prop where
  disjoint : (S : Set ι).PairwiseDisjoint (fun i => unit (a i))
  cost : volume.real (missing S a l u) ≤ g

namespace Line

variable (D : Line S a l u g)

include D

theorem apart {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (lt : a i < a j) :
    a i + 1 ≤ a j := by
  by_contra! overlap
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  exact disjoint_left.mp (D.disjoint hi hj ne)
    (show (a i + 1 + a j) / 2 ∈ unit (a i) from ⟨by linarith, by linarith⟩)
    ⟨by linarith, by linarith⟩

private theorem forward {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (bot : l ≤ a i) (top : a j ≤ u) (le : a i ≤ a j) :
    ∃ z : ℤ, |a j - (a i + z)| ≤ g := by
  classical
  let T := S.filter fun r => a i ≤ a r ∧ a r < a j
  let V := ⋃ r ∈ T, unit (a r)
  have sub : (T : Set ι) ⊆ S := Finset.filter_subset ..
  have incl : V ⊆ Ioo (a i) (a j) := by
    intro x h
    obtain ⟨r, hr, left, right⟩ := mem_iUnion₂.mp h
    obtain ⟨mem, lo, lt⟩ := Finset.mem_filter.mp hr
    exact ⟨lo.trans_lt left, right.trans_le (D.apart mem hj lt)⟩
  have out : Ioo (a i) (a j) \ V ⊆ missing S a l u := by
    rintro x ⟨⟨hx, hx'⟩, miss⟩
    refine ⟨⟨bot.trans hx.le, hx'.le.trans top⟩, ?_⟩
    intro h
    obtain ⟨r, hr, left, right⟩ := mem_iUnion₂.mp h
    have low : a i ≤ a r := le_of_not_gt fun lt =>
      (not_lt.mpr (D.apart hr hi lt)) (hx.trans right)
    exact miss (mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, low, left.trans hx'⟩,
      left, right⟩)
  have size : volume.real V = T.card := by
    have dis : (T : Set ι).PairwiseDisjoint (fun i => unit (a i)) :=
      fun _ hi _ hj => D.disjoint (sub hi) (sub hj)
    unfold V
    rw [measureReal_biUnion_finset dis
      (fun _ _ => measurableSet_Ioo) (fun _ _ => measure_Ioo_lt_top.ne)]
    simp [unit, Real.volume_real_Ioo]
  have bound := (measureReal_mono out (measure_ne_top_of_subset sdiff_subset
    (measure_Icc_lt_top (μ := volume)).ne)).trans D.cost
  have mv : MeasurableSet V := T.measurableSet_biUnion fun _ _ => measurableSet_Ioo
  rw [measureReal_sdiff incl mv measure_Ioo_lt_top.ne, size, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr le)] at bound
  have nn := measureReal_mono (μ := volume) incl measure_Ioo_lt_top.ne
  rw [size, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr le)] at nn
  refine ⟨T.card, ?_⟩
  rw [Int.cast_natCast, abs_of_nonneg (by linarith)]
  linarith

theorem difference {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (yi : a i ∈ Icc l u) (yj : a j ∈ Icc l u) :
    ∃ z : ℤ, |a j - (a i + z)| ≤ g := by
  rcases le_total (a i) (a j) with le | le
  · exact D.forward hi hj yi.1 yj.2 le
  obtain ⟨z, hz⟩ := D.forward hj hi yj.1 yi.2 le
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, show a j - (a i + -(z : ℝ)) = -(a i - (a j + z)) by ring, abs_neg]
  exact hz

private theorem near (small : g < 1 / 4) {y : ℝ} (lo : l + 1 ≤ y) (hi : y + 1 ≤ u) :
    ∃ i ∈ S, a i ∈ Icc l u ∧ |a i - y| < 3 / 4 := by
  by_contra! empty
  have sub : Ioo (y + 1 / 4) (y + 3 / 4) ⊆ missing S a l u := by
    rintro x ⟨left, right⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro mem
    obtain ⟨i, h, bot, top⟩ := mem_iUnion₂.mp mem
    have err := empty i h ⟨by linarith, by linarith⟩
    exact err.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have b := (measureReal_mono sub (measure_ne_top_of_subset sdiff_subset
    (measure_Icc_lt_top (μ := volume)).ne)).trans D.cost
  rw [Real.volume_real_Ioo] at b
  linarith [le_max_left (y + 3 / 4 - (y + 1 / 4)) 0]

/-- All starts fit the same mesh, and every requested mesh point in
the interior has an actual interval. The phase precedes that request. -/
theorem phase (small : g < 1 / 4) (room : l + 2 ≤ u) :
    ∃ v : ℝ, (∀ i ∈ S, a i ∈ Icc l u → ∃ z : ℤ, |a i - (v + z)| ≤ g) ∧
      ∀ z : ℤ, l + 1 ≤ v + z → v + z + 1 ≤ u → ∃ i ∈ S, |a i - (v + z)| ≤ g := by
  obtain ⟨i, hi, yi, _⟩ := D.near small (le_refl (l + 1)) (by linarith)
  refine ⟨a i, fun _ hj yj => D.difference hi hj yi yj, ?_⟩
  intro z bot top
  obtain ⟨j, hj, yj, close⟩ := D.near small bot top
  obtain ⟨r, hr⟩ := D.difference hi hj yi yj
  have ez : r = z := by
    obtain ⟨p, q⟩ := abs_lt.mp close
    obtain ⟨s, t⟩ := abs_le.mp hr
    have a : (r : ℝ) < (z : ℝ) + 1 := by linarith
    have b : (z : ℝ) < (r : ℝ) + 1 := by linarith
    have c : r < z + 1 := by exact_mod_cast a
    have d : z < r + 1 := by exact_mod_cast b
    omega
  exact ⟨j, hj, ez ▸ hr⟩

end Line

end SquarePacking.Deficiency.ColumnPitch
