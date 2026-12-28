module

public import SquarePacking.WastedSpace.SharpWaste.PhaseVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation on one line through a packing

Subtracting the accrued rates of the open tiles from the forward
coordinate gives a nondecreasing lift, by disjointness. A finite set
of tiles suffices on any bounded square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*}

/-- No angular cutoff is imposed. Outside the open interiors this is
the phase of the background. -/
def axialPhase (tile : ι → UnitSquare) (p : Point) : ℂ :=
  gridPhase (p.2 - ∑' i, tileForward (tile i) p)

@[simp] theorem norm_axialPhase (tile : ι → UnitSquare) (p : Point) :
    ‖axialPhase tile p‖ = 1 := norm_gridPhase _

theorem measurable_axialPhase {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) :
    Measurable (axialPhase tile) := by
  let : Countable ι := countable_tiles tile hd
  exact continuous_gridPhase.measurable.comp
    (measurable_snd.sub (Measurable.tsum fun i => measurable_tileForward (tile i)))

theorem axialPhase_interior {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {p : Point} {i : ι} (hi : p ∈ (tile i).openTile) :
    axialPhase tile p = (tile i).verticalPhase p := by
  unfold axialPhase tileForward
  rw [tsum_eq_single i (fun j hj => indicator_of_notMem
    (fun h => disjoint_left.mp (hd hj) h hi) _), indicator_of_mem hi]
  rfl

/-- The remaining rate is one in the gaps and one minus the cosine in each tile. -/
def lineDrift (tile : ι → UnitSquare) (s : Finset ι) (p : Point) : ℝ :=
  1 - ∑ i ∈ s, forwardRate (tile i) p

theorem drift_inside {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {s : Finset ι} {i : ι} (hi : i ∈ s) {p : Point} (hp : p ∈ (tile i).openTile) :
    lineDrift tile s p = 1 - Real.cos (tile i).angle := by
  unfold lineDrift forwardRate
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => indicator_of_notMem
    (fun h => disjoint_left.mp (hd hj) h hp) _), indicator_of_mem hp]

theorem drift_outside {tile : ι → UnitSquare} {s : Finset ι} {p : Point}
    (hp : ∀ i ∈ s, p ∉ (tile i).openTile) : lineDrift tile s p = 1 := by
  unfold lineDrift forwardRate
  rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (hp i hi) _), sub_zero]

theorem drift_bounds {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (p : Point) : 0 ≤ lineDrift tile s p ∧ lineDrift tile s p ≤ 2 := by
  by_cases h : ∃ i ∈ s, p ∈ (tile i).openTile
  · obtain ⟨i, hi, hp⟩ := h
    rw [drift_inside hd hi hp]
    exact ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith [Real.neg_one_le_cos (tile i).angle]⟩
  · push Not at h
    rw [drift_outside h]
    norm_num

def driftLift (tile : ι → UnitSquare) (s : Finset ι) (x t : ℝ) : ℝ :=
  t - ∑ i ∈ s, accrued (tile i) x t

theorem driftLift_sub (tile : ι → UnitSquare) (s : Finset ι) (x : ℝ) {u v : ℝ} (huv : u ≤ v) :
    driftLift tile s x v - driftLift tile s x u =
      ∫ t in Icc u v, lineDrift tile s (x, t) := by
  have h (i : ι) (_ : i ∈ s) : IntegrableOn (fun t => forwardRate (tile i) (x, t)) (Ioc u v) :=
    (integrable_rate_section _ _).integrableOn
  unfold lineDrift driftLift
  rw [integral_Icc_eq_integral_Ioc, integral_sub (integrableOn_const measure_Ioc_lt_top.ne)
    (integrable_finsetSum s h), integral_finsetSum s h, setIntegral_const,
    Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr huv), smul_eq_mul, mul_one]
  simp_rw [← accrued_sub _ _ huv]
  rw [Finset.sum_sub_distrib]
  ring

/-- Full line budget on the interval of half-length `R`. -/
def lineBudget (tile : ι → UnitSquare) (s : Finset ι) (R x : ℝ) : ℝ :=
  2 * Real.pi * (∫ t in Icc (-R) R, lineDrift tile s (x, t)) +
    ∑ i ∈ s, jumpCost (tile i) x

theorem lineBudget_nonneg {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) (R x : ℝ) : 0 ≤ lineBudget tile s R x :=
  add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => (drift_bounds hd s _).1))
    (Finset.sum_nonneg fun _ _ => jumpCost_nonneg ..)

/-- Total variation, including discontinuities, on each individual line. -/
theorem axial_variation_le {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (s : Finset ι) {R : ℝ} (hR : 0 ≤ R) (x : ℝ)
    (cover : ∀ t ∈ Icc (-R) R, ∀ i, (x, t) ∈ (tile i).openTile → i ∈ s) :
    eVariationOn (fun t => axialPhase tile (x, t)) (Icc (-R) R) ≤
      ENNReal.ofReal (lineBudget tile s R x) := by
  have mono : Monotone (driftLift tile s x) := by
    intro u v huv
    rw [← sub_nonneg, driftLift_sub _ _ _ huv]
    exact integral_nonneg fun _ => (drift_bounds hd s _).1
  choose J hj step using fun i => exists_jump_bound (tile i) x
  have V := phase_variation_le s (a := -R) (b := R) (driftLift tile s x) mono
    (fun i => chordResidual (tile i) x) J (fun i => jumpCost (tile i) x) hj step
  rw [driftLift_sub _ _ _ (neg_le_self hR)] at V
  refine le_trans (le_of_eq (eVariationOn.eq_of_eqOn ?_)) V
  intro t ht
  have sum : (∑' i, tileForward (tile i) (x, t)) = ∑ i ∈ s, tileForward (tile i) (x, t) :=
    tsum_eq_sum (fun i hi => indicator_of_notMem (fun hp => hi (cover t ht i hp)) _)
  simp only [axialPhase, sum, driftLift, chordResidual, Finset.sum_sub_distrib]
  congr 1
  ring

end SquarePacking.WastedSpace.SharpWaste
