module

public import SquarePacking.Deficiency.WallSequence.Sides
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The available width for a common ordered height -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

/-- Stay at least E² inside the cut, whichever side of the midpoint
was chosen. This leaves a full cell of length R for the cap test. -/
def band (k E : ℝ) (f : Bool) :=
  if f then Icc (k / 2 + 2 * E ^ 2) k else Icc 0 (k / 2 - 2 * E ^ 2)

theorem band_part {k E : ℝ} (pe : 0 < E) (f : Bool) :
    MeasurableSet (band k E f) ∧ band k E f ⊆ half k f ∧ band k E f ⊆ Icc 0 k := by
  cases f <;> simp only [band, half, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨measurableSet_Icc, fun x hx => ?_, fun x hx => ?_⟩
  · exact show x ≤ k / 2 by nlinarith [hx.2]
  · exact ⟨hx.1, by nlinarith [hx.1, hx.2]⟩
  · exact show ¬x ≤ k / 2 by nlinarith [hx.1]
  · exact ⟨by nlinarith [hx.1, hx.2], hx.2⟩

theorem available {k E ε θ : ℝ} (f : Bool) (pk : 0 < k) (pt : 0 < θ)
    (st : 4 * θ < 1 / 2) (se : E ^ 2 ≤ θ * k) (small : ε ≤ θ)
    {X : Set ℝ} (mx : MeasurableSet X) (loss : volume X ≤ ENNReal.ofReal (ε * k)) :
    ENNReal.ofReal ((1 / 2 - 4 * θ) * k) ≤
      volume (band k E f \ X) - ENNReal.ofReal (θ * k) := by
  have ok : 0 < 1 / 2 - 4 * θ := sub_pos.mpr st
  apply ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
  apply ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := θ * k))
  apply le_trans _ (show volume (band k E f) ≤ ENNReal.ofReal (θ * k) +
      volume (band k E f \ X) from ?_)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    cases f <;> simp only [band, Bool.false_eq_true, ↓reduceIte, Real.volume_Icc] <;>
      apply ENNReal.ofReal_le_ofReal <;> linarith
  · rw [← measure_inter_add_sdiff (band k E f) mx]
    exact add_le_add ((measure_mono inter_subset_right).trans (loss.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small pk.le)))) le_rfl

/-- The positive slack in L is also available when the low limit is zero. -/
theorem slack {l L : ℝ} (hl : l < L) :
    ∃ θ > (0 : ℝ), 4 * θ < 1 / 2 ∧
      l + θ + 4 * θ * (diskArea 200).toReal < 2 * L * (1 / 2 - 4 * θ) := by
  let g := fun t : ℝ => 2 * L * (1 / 2 - 4 * t) - (l + t + 4 * t * (diskArea 200).toReal)
  have cg : Continuous g := by unfold g; fun_prop
  have pos : 0 < g 0 := by unfold g; linarith
  have good := cg.continuousWithinAt (s := Ioi 0) (x := 0) (lt_mem_nhds pos)
  obtain ⟨t, ht, st, gt⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (a := (0 : ℝ)) (s := Ioi 0))).and ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).and
    (eventually_mem_set.mpr good))).exists
  exact ⟨t, ht, by linarith [show t < 1 / 8 from st], sub_pos.mp (show 0 < g t from gt)⟩

theorem enough {E k w l L θ ε : ℝ} {a v : ℝ≥0∞}
    (pk : 0 < k) (pe : 0 < E) (nl : 0 ≤ l) (pl : 0 < L) (pt : 0 < θ)
    (st : 4 * θ < 1 / 2) (ne : 0 ≤ ε) (se : ε ≤ θ) (nw : 0 ≤ w) (sw : w ≤ E)
    (test : l + θ + 4 * θ * (diskArea 200).toReal < 2 * L * (1 / 2 - 4 * θ))
    (lowBound : a / ENNReal.ofReal E ≤ ENNReal.ofReal (l + θ))
    (width : ENNReal.ofReal ((1 / 2 - 4 * θ) * k) ≤ v) :
    a + 2 * ENNReal.ofReal (2 * ε * ((diskArea 200).toReal * w)) <
      ENNReal.ofReal (2 * (E / k * L)) * v := by
  have pos : 0 < 1 / 2 - 4 * θ := sub_pos.mpr st
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr pe).ne' ENNReal.ofReal_ne_top] at lowBound
  apply lt_of_le_of_lt (add_le_add lowBound (le_refl _))
  apply lt_of_lt_of_le _ (mul_le_mul_right width _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  calc
    _ ≤ (l + θ) * E + 2 * (2 * θ * ((diskArea 200).toReal * E)) := by gcongr
    _ = (l + θ + 4 * θ * (diskArea 200).toReal) * E := by ring
    _ < 2 * L * (1 / 2 - 4 * θ) * E := mul_lt_mul_of_pos_right test pe
    _ = _ := by field_simp

end SquarePacking.Deficiency.WallSequence
