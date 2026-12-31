module

public import SquarePacking.SquareCovering.Sharp.Wide
import Mathlib.Tactic.Linarith

/-! # A smooth positive majorant for all nearby tile inclinations -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

/-- Take the maximum before smoothing. Every tile within the smaller
buffer then contributes its full inclination at every kernel point. -/
def peak (t : Fin n → UnitSquare) (x : Point) :=
  ⨆ i, (box (t i).center 65).indicator (fun _ => (t i).inclination) x

theorem peak_measurable (t : Fin n → UnitSquare) : Measurable (peak t) :=
  Measurable.iSup fun _ => measurable_const.indicator (measurableSet_box ..)

theorem peak_nonneg (t : Fin n → UnitSquare) (x : Point) : 0 ≤ peak t x :=
  Real.iSup_nonneg fun i => indicator_nonneg (fun _ _ => (t i).inclination_nonneg) x

theorem peak_le {x : Point} {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ i, dist x (t i).center ≤ 65 → (t i).inclination ≤ b) : peak t x ≤ b := by
  apply Real.iSup_le _ hb
  intro i
  by_cases hx : x ∈ box (t i).center 65
  · rw [indicator_of_mem hx]; exact bound i (near_box hx)
  rw [indicator_of_notMem hx]; exact hb

theorem peak_bound (t : Fin n → UnitSquare) (x : Point) : |peak t x| ≤ 1 :=
  (abs_of_nonneg (peak_nonneg t x)).trans_le (peak_le zero_le_one fun _ _ => inclination_le_one _)

theorem peak_dominates {x z : Point} (hit : z ∈ (complete t L i).closedTile)
    (near : dist z x ≤ 64) : (complete t L i).inclination ≤ peak t x := by
  rcases i with i | ⟨q, j⟩
  · have a := near_box (disk_subset_box _ _ ((t i).closedTile_subset_disk hit))
    have b : dist x (t i).center ≤ 65 := by
      linarith only [dist_triangle x z (t i).center, dist_comm x z, near, a]
    have h : x ∈ box (t i).center 65 := by
      rwa [mem_box_iff, ← Real.dist_eq, ← Real.dist_eq, ← max_le_iff, ← Prod.dist_eq]
    apply le_ciSup_of_le (f := fun j => (box (t j).center 65).indicator
      (fun _ => (t j).inclination) x) (Set.finite_range _).bddAbove i
    exact (indicator_of_mem h (fun _ => (t i).inclination)).symm.le
  · exact (gridSquare_inclination (q.gridIndex j)).trans_le (peak_nonneg t x)

theorem peak_local (t : Fin n → UnitSquare) : LocallyIntegrable (peak t) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  exact (integrableOn_const (C := (1 : ℝ)) hk.measure_ne_top).mono'
    (peak_measurable _).aestronglyMeasurable (ae_of_all _ (peak_bound t))

def envelope (t : Fin n → UnitSquare) :=
  convolution (peak t) angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume

theorem envelope_regular (t : Fin n → UnitSquare) : ContDiff ℝ ∞ (envelope t) :=
  compact_angleKernel.contDiff_convolution_right _ (peak_local _) contDiff_angleKernel

theorem envelope_between {a b : ℝ}
    (near : ∀ x ∈ disk p (1 / 200), peak t x ∈ Icc a b) :
    envelope t p ∈ Icc a b := by
  let k (x : Point) := angleKernel (p - x)
  have hi : Integrable k := integrable_angleKernel_sub p
  have one : (∫ x, k x) = 1 := integral_angleKernel_sub p
  have int : Integrable fun x => k x * peak t x :=
    hi.mul_bdd (peak_measurable _).aestronglyMeasurable (ae_of_all _ (peak_bound t))
  have eq : envelope t p = ∫ x, k x * peak t x :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have cmp (x) : k x * peak t x ∈ Icc (k x * a) (k x * b) := by
    by_cases e : k x = 0
    · simp [e]
    have h := near x (angleKernel_support p e)
    exact ⟨mul_le_mul_of_nonneg_left h.1 (angleKernel_nonneg _),
      mul_le_mul_of_nonneg_left h.2 (angleKernel_nonneg _)⟩
  have lo := integral_mono (hi.mul_const a) int fun x => (cmp x).1
  have up := integral_mono int (hi.mul_const b) fun x => (cmp x).2
  rw [integral_mul_const, one, one_mul] at lo up
  rw [eq]
  exact ⟨lo, up⟩

theorem envelope_bounds (t : Fin n → UnitSquare) (p : Point) : envelope t p ∈ Icc 0 1 :=
  envelope_between fun x _ => ⟨peak_nonneg t x, le_trans (le_abs_self _) (peak_bound t x)⟩

theorem envelope_dominates {z : Point} (hit : z ∈ (complete t L i).closedTile)
    (near : dist z p ≤ 60) : (complete t L i).inclination ≤ envelope t p := by
  apply (envelope_between (b := 1) (t := t) (p := p) (a := (complete t L i).inclination) ?_).1
  intro x hx
  refine ⟨peak_dominates hit ?_, (le_abs_self _).trans (peak_bound t x)⟩
  exact (dist_triangle z p x).trans (by
    linarith only [near, dist_comm p x, near_box (disk_subset_box _ _ hx)])

theorem envelope_gradient (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p)) (p : Point) :
    ‖fderiv ℝ (envelope t) p‖ ≤ kernelVariation * (128 * (K * density t L 200 p)) := by
  obtain ⟨i, hi, _⟩ := c.label hl p
  let a := (complete t L i).inclination
  let B := 128 * (K * density t L 200 p)
  have nb : 0 ≤ B := by unfold B density; positivity
  apply convolution_derivative (peak_measurable _) (peak_local _) (peak_bound t) nb (b := a)
  intro x hx
  have b := near_box (disk_subset_box _ _ hx)
  rw [abs_le]
  have low : a ≤ peak t x := peak_dominates hi (by rw [dist_comm]; linarith only [b])
  refine ⟨by linarith only [low, nb], sub_le_iff_le_add.mpr (peak_le
    (add_nonneg nb (complete t L i).inclination_nonneg) ?_)⟩
  intro j hj
  have near : dist (t j).center p ≤ 80 := by
    linarith only [dist_triangle (t j).center x p, dist_comm (t j).center x, b, hj]
  have center : (t j).center ∈ (t j).closedTile := by
    simp [UnitSquare.closedTile, UnitSquare.coord]
  have e := chain c hl hk h 7 near (by simp : dist p p ≤ 80)
    (by norm_num; linarith only [near]) (label_tile L center) ⟨i, hi, rfl⟩
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    ((abs_inclination_sub_le (t j) (complete t L i)).trans
      (e.trans_eq (by norm_num [B]))))

end SquarePacking.SquareCovering.Sharp
