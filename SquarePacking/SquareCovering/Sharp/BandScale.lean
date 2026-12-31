module

public import SquarePacking.SquareCovering.Sharp.FlatSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a single cutoff for all fourfold tilt bands -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {C k s P E W : ℝ}

def bandRadius (s : ℝ) := 100 / s ^ 2

def bandBudget (k s : ℝ) := k * (k * s) * bandRadius s

def bandFlat (C k : ℝ) :=
  80000 * k + 40000 * (k + 2 * Real.pi * (100 * C * k ^ 3 + 400 * k ^ 2))

theorem band_cutoff (C : ℝ) : ∃ k > 0, k ≤ 1 / 16 ∧ bandFlat C k ≤ 20 := by
  have h : Continuous (bandFlat C) := by unfold bandFlat; fun_prop
  have z : bandFlat C 0 < 20 := by norm_num [bandFlat]
  have ev := h.continuousAt.eventually (gt_mem_nhds z)
  obtain ⟨k, hk, ok⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT
    (by norm_num : (0 : ℝ) < 1 / 16))).and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨k, hk.1, hk.2, le_of_lt ok⟩

theorem band_room (pk : 0 < k) (sk : k ≤ 1 / 16) (ps : 0 < s) (ss : s ≤ 1) :
    k * s ≤ 1 / 16 ∧
    2 * bandRadius s + bandBudget k s ≤ 3 * bandRadius s := by
  have sm := (mul_le_of_le_one_right pk.le ss).trans sk
  have small := mul_le_of_le_one_right pk.le (sm.trans (by norm_num : (1 : ℝ) / 16 ≤ 1))
  refine ⟨sm, ?_⟩
  have pr : 0 ≤ bandRadius s := by unfold bandRadius; positivity
  unfold bandBudget
  linarith [mul_le_of_le_one_left pr (small.trans (by linarith))]

theorem band_flat (pk : 0 < k) (ok : bandFlat C k ≤ 20) (ps : 0 < s) (ss : s ≤ 1) :
    (s ^ 2) ^ 2 * flatError C (bandRadius s) (k * s) (bandBudget k s) ≤ 20 := by
  apply le_trans _ ok
  unfold flatError bandBudget bandRadius bandFlat
  field_simp
  linarith only [ss]

def widthFactor (P k : ℝ) := P / k + 6 * P / k ^ 2 + 3 * P + 600

theorem band_width (pk : 0 < k) (ps : 0 < s) (ss : s ≤ 1)
    (pp : 0 < P) (ne : 0 ≤ E) (ew : E ≤ W) (large : 1 ≤ W * s) :
    sectionLoss (P * E) (3 * bandRadius s) (bandBudget k s) (k * s) ≤
      widthFactor P k * W / s := by
  have nw : 0 ≤ W := ne.trans ew
  have h : P * E ≤ P * W := mul_le_mul_of_nonneg_left ew pp.le
  have eq : sectionLoss (P * E) (3 * bandRadius s) (bandBudget k s) (k * s) =
      P * E / (k * s) + (6 * (P * E)) / (k ^ 2 * s) + 3 * (P * E) + 600 / s ^ 2 := by
    unfold sectionLoss windowLoss bandBudget bandRadius
    field_simp
    ring
  have sub : P * E ≤ P * W / s := (le_div_iff₀ ps).mpr
    ((mul_le_of_le_one_right (mul_nonneg pp.le ne) ss).trans h)
  have sub' : 1 / s ^ 2 ≤ W / s := by field_simp; linarith only [large]
  rw [eq]
  apply le_trans (b := P * W / (k * s) + (6 * (P * W)) / (k ^ 2 * s) +
    3 * (P * W / s) + 600 * (W / s))
  · have a : 600 / s ^ 2 ≤ 600 * (W / s) := by
      simpa only [← mul_div_assoc, mul_one] using
        mul_le_mul_of_nonneg_left sub' (by norm_num : (0 : ℝ) ≤ 600)
    gcongr
  unfold widthFactor
  exact le_of_eq (by ring)

end SquarePacking.SquareCovering.Sharp
