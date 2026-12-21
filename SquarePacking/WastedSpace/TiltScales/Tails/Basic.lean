module

public import SquarePacking.WastedSpace.TiltScales.FourOrientations
public import SquarePacking.WastedSpace.TiltScales.Near
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneously sharp tails at a finite set of powers -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

/-- The endpoint is always included for the main staircase. -/
def sources (B : Finset ℝ) := insert (2 / 5 : ℝ) B

def levels (B : Finset ℝ) := sources B ∪ (sources B).image (· / 2)

/-- Number of signed orientations, including the almost upright one. -/
def budget (B : Finset ℝ) := (levels B).card + 1

def Valid (B : Finset ℝ) := ∀ b ∈ B, b ∈ Ioc (0 : ℝ) (2 / 5)

def threshold (L b : ℝ) := L ^ (-b)
def scale (L : ℝ) := L ^ (1 / 5 : ℝ)
def cost (L : ℝ) := L ^ (3 / 5 : ℝ)

/-- One common positive lower constant, for all thresholds in B. -/
def Sharp {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (B : Finset ℝ) (c : ℝ) :=
  ∀ b ∈ B, c * cost L ^ 2 ≤ P.tiltTail (threshold L b) * threshold L b ^ (3 / 2 : ℝ)

variable {B : Finset ℝ} {L b : ℝ}

theorem Valid.source (h : Valid B) (hb : b ∈ sources B) : b ∈ Ioc (0 : ℝ) (2 / 5) := by
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨by norm_num, le_rfl⟩
  exact h b hb

theorem Valid.level (h : Valid B) (hb : b ∈ levels B) : b ∈ Ioc (0 : ℝ) (2 / 5) := by
  rcases Finset.mem_union.mp hb with hb | hb
  · exact h.source hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨u,v⟩ := h.source ha
  exact ⟨by linarith, by linarith⟩

theorem threshold_pos (hl : 0 < L) (b : ℝ) : 0 < threshold L b :=
  Real.rpow_pos_of_pos hl _

theorem half (hl : 0 < L) (b : ℝ) : threshold L (b / 2) = Real.sqrt (threshold L b) := by
  rw [threshold, threshold, Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]
  ring_nf

theorem powers (hl : 0 < L) : scale L ^ 5 = L ∧ scale L ^ 3 = cost L ∧
    threshold L (2 / 5) = 1 / scale L ^ 2 ∧ threshold L (1 / 5) = 1 / scale L := by
  unfold threshold scale cost
  rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_mul_natCast hl.le,
    ← Real.rpow_mul_natCast hl.le, Real.rpow_neg hl.le, Real.rpow_neg hl.le]
  norm_num

theorem large_scale : Tendsto scale atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)

theorem small (hb : 0 < b) : Tendsto (fun L => threshold L b) atTop (nhds 0) :=
  tendsto_rpow_neg_atTop hb

theorem separate {a : ℝ} (hab : a < b) (K : ℝ) :
    ∀ᶠ L in atTop, K * threshold L b < threshold L a := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_gt_atTop K)] with L hl h
  apply (mul_lt_mul_of_pos_right h (threshold_pos hl b)).trans_eq
  rw [threshold, ← Real.rpow_add hl]
  congr 1
  ring

end SquarePacking.WastedSpace.Tails
