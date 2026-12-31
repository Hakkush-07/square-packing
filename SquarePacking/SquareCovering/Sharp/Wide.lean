module

public import SquarePacking.SquareCovering.Sharp.Material
public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Control across a fixed buffer around a moving section -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem near_box {x p : Point} {r : ℝ} (hx : x ∈ box p r) : dist x p ≤ r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  exact mem_box_iff.mp hx

theorem buffer_mass (t : Fin n → UnitSquare) (L : ℝ) {x p : Point} (hx : dist x p ≤ 80) :
    density t L 12 x ≤ density t L 200 p := by
  apply ENNReal.toReal_mono (localMass_ne_top _ _ _ _)
  apply Finset.sum_le_sum
  intro i _
  apply measure_mono
  rintro z ⟨hz, h⟩
  refine ⟨?_, h⟩
  let f := Complex.equivRealProdCLM.symm
  have b : dist (f x) (f p) ≤ 160 := by
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hx
    change |x.1 - p.1| + |x.2 - p.2| ≤ 160
    linarith only [hx.1, hx.2]
  change dist (f z) (f p) < 200
  change dist (f z) (f x) < 12 at hz
  linarith only [dist_triangle (f z) (f x) (f p), b, hz]

/-- Bisect in physical space. At each midpoint an incident tile exists,
even in the exterior. All comparison disks stay in a common buffer. -/
theorem chain (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (m : ℕ) {x y : Point} {a b : ℝ} (hx : dist x p ≤ 80) (hy : dist y p ≤ 80)
    (apart : dist x y ≤ 2 ^ m) (ha : Label t L x a) (hb : Label t L y b) :
    orientationDist a b ≤ 2 ^ m * (K * density t L 200 p) := by
  induction m generalizing x y a b with
  | zero =>
    rw [pow_zero, one_mul]
    have z : x ∈ disk y 4 := by
      rw [pow_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at apart
      exact near_disk (by linarith only [apart.1, apart.2])
    exact (h.compare z (show y ∈ disk y 4 from Metric.mem_ball_self (by norm_num)) ha hb).trans
      (mul_le_mul_of_nonneg_left (buffer_mass t L hy) hk)
  | succ m ih =>
    let z := midpoint ℝ x y
    have near : dist z p ≤ 80 := by
      exact (convex_closedBall p 80).midpoint_mem (x := x) (y := y) hx hy
    have a₁ : dist x z ≤ 2 ^ m := by
      rw [dist_left_midpoint]
      norm_num
      rw [pow_succ] at apart
      linarith only [apart]
    have a₂ : dist z y ≤ 2 ^ m := by
      rw [dist_midpoint_right]
      norm_num
      rw [pow_succ] at apart
      linarith only [apart]
    have hz := c.label hl z
    apply (orientationDist_triangle a _ b).trans
    apply (add_le_add (ih hx near a₁ ha hz) (ih near hy a₂ hz hb)).trans_eq
    rw [pow_succ]
    ring

end SquarePacking.SquareCovering.Sharp
