module

public import SquarePacking.SquareCovering.Sharp.Material
public import SquarePacking.WastedSpace.SharpWaste.TileMean
public import SquarePacking.WastedSpace.SharpWaste.BoxCover
import Mathlib.Tactic.Linarith

/-! # The signed reference field and the common angular branch on a box -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}
  {z : Point}

def boxCost (t : Fin n → UnitSquare) (L K : ℝ) (p : Point) :=
  ((1 + kernelVariation) * 9 * K) * density t L 12 p

theorem cost_continuous (t : Fin n → UnitSquare) (L K : ℝ) : Continuous (boxCost t L K) :=
  continuous_const.mul (continuous_density ..)

theorem cost_nonneg (t : Fin n → UnitSquare) (L : ℝ) (hk : 0 ≤ K) (p : Point) :
    0 ≤ boxCost t L K p := by
  have := variation_nonneg
  unfold boxCost density
  positivity

theorem moving_cost (c : Covers t (rect L L)) (hl : 0 ≤ L) (K : ℝ) (hr : 0 ≤ r) :
    Integrable (fun z => ∫ p in box z r, boxCost t L K p) ∧
      (∫ z, ∫ p in box z r, boxCost t L K p) =
        (2 * r) ^ 2 * (((1 + kernelVariation) * 9 * K) * ((diskArea 12).toReal *
          (n - L ^ 2 : ℝ))) := by
  obtain ⟨iw, ew⟩ := density_integral c hl 12
  obtain ⟨ig, eg⟩ := integral_moving_box (cost_continuous t L K).measurable (iw.const_mul _) hr
  exact ⟨ig, eg.trans (by simp only [boxCost, integral_const_mul, ew])⟩

/-- A smooth extension of the signed angle from the central arc. -/
def reference (t : Fin n → UnitSquare) (L : ℝ) :=
  average t L (signedCap (Real.pi / 8))

theorem reference_smooth (t : Fin n → UnitSquare) (L : ℝ) : ContDiff ℝ 1 (reference t L) :=
  (average_regular t L (abs_signedCap_le (by positivity : 0 ≤ Real.pi / 8))).of_le (by simp)

theorem angle_fields (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (h : Control t L (fun p => K * density t L 12 p)) (p : Point) :
    let w := boxCost t L K p
    let a := average t L UnitSquare.inclination
    ‖fderiv ℝ a p‖ ≤ w ∧ ‖fderiv ℝ (reference t L) p‖ ≤ w ∧
    ∀ i, p ∈ (complete t L i).closedTile →
      |a p - (complete t L i).inclination| ≤ w ∧
      ((complete t L i).inclination ≤ Real.pi / 8 →
        |reference t L p - (complete t L i).signedAngle| ≤ w) := by
  intro w a
  have hp : 0 < Real.pi / 8 := by positivity
  have bound (q : UnitSquare) : |q.inclination| ≤ 1 := by
    rw [abs_of_nonneg q.inclination_nonneg]; exact inclination_le_one q
  have lip (q u : UnitSquare) : |q.inclination - u.inclination| ≤
      9 * orientationDist q.angle u.angle := by
    linarith only [abs_inclination_sub_le q u, abs_nonneg (q.inclination - u.inclination)]
  have nn := h.nonneg p
  have v := mul_nonneg variation_nonneg nn
  have g : kernelVariation * (9 * (K * density t L 12 p)) ≤ w := by
    unfold w boxCost; linarith only [nn]
  have b : 9 * (K * density t L 12 p) ≤ w := by unfold w boxCost; linarith only [v]
  refine ⟨(component_derivative c hl h bound (by norm_num) lip p).trans g,
    (gradients c hl h hp le_rfl p).1.trans g, fun i hi => ?_⟩
  refine ⟨(component_error c hl h (incident_near hi) (by norm_num) bound lip).trans b, ?_⟩
  intro small
  rw [← signedCap_eq le_rfl small]
  exact (component_error c hl h (incident_near hi) (by norm_num)
    (abs_signedCap_le hp.le) (fun q u => (cap_components_le hp le_rfl q u).1)).trans b

/-- A single near-upright tile fixes the signed branch everywhere in a
buffered box. The threshold is independent of the side and box radius. -/
theorem common_branch (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p)) (hr : 0 ≤ r) (buf : r + 2 ≤ s)
    (low : (∫ p in box z s, boxCost t L K p) ≤ Real.pi / 96)
    (hi : z ∈ (complete t L i).closedTile) (small : (complete t L i).inclination ≤ Real.pi / 16)
    (j : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))
      (hit : (box z r ∩ (complete t L j).closedTile).Nonempty) :
    (complete t L j).inclination ≤ Real.pi / 8 := by
  let a := average t L UnitSquare.inclination
  have bound (q : UnitSquare) : |q.inclination| ≤ 1 := by
    rw [abs_of_nonneg q.inclination_nonneg]; exact inclination_le_one q
  have ca : ContDiff ℝ 1 a := (average_regular t L bound).of_le (by simp)
  have test (k) (mem : (box z r ∩ (complete t L k).closedTile).Nonempty) :=
    tile_mean_error ca (by linarith : 0 < s) (integrableOn_box (cost_continuous t L K) z s)
      (cost_nonneg _ _ hk) (fun p _ => (angle_fields c hl h p).1)
      (complete t L k) (tile_inside_box buf _ mem)
      (fun p hp => ((angle_fields c hl h p).2.2 k hp).1)
  have center : z ∈ box z r := mem_box_iff.mpr (by simp [hr])
  linarith only [(abs_le.mp (test i ⟨z, center, hi⟩)).1,
    (abs_le.mp (test j hit)).2, small, low]

end SquarePacking.SquareCovering.Sharp
