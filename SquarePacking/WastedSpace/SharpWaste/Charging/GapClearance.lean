module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Patch
public import SquarePacking.Geometry.ContactChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clearance at an interior point of a trimmed contact

A third tile through the point would reach one of the two
upright cores. The third tile can have arbitrary orientation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {p : Point} {η : ℝ} {q a b : UnitSquare}

structure InteriorGap (a b : UnitSquare) (η : ℝ) (p : Point) : Prop where
  pos : 0 < η
  small : η ≤ 1 / 10
  lower : a.inclination ≤ η / 16
  upper : b.inclination ≤ η / 16
  xa : |p.1 - a.center.1| ≤ 1 / 2 - η
  xb : |p.1 - b.center.1| ≤ 1 / 2 - η
  ya : |p.2 - a.center.2 - 1 / 2| ≤ η / 8
  yb : |p.2 - b.center.2 + 1 / 2| ≤ η / 8

private theorem traverse (hp : p ∈ q.closedTile) (pe : 0 < η) (sm : η ≤ 1 / 10) :
    ∃ z ∈ q.closedTile, |z.1 - p.1| ≤ η / 2 ∧ |z.2 - p.2| ∈ Icc (η / 4) η := by
  let e := Complex.equivRealProdCLM.symm
  have near : ‖e q.center - e p‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact le_of_lt (q.closedTile_subset_disk hp)
  have dx : |q.center.1 - p.1| ≤ 1 := (Complex.abs_re_le_norm _).trans near
  have dy : |q.center.2 - p.2| ≤ 1 := (Complex.abs_im_le_norm _).trans near
  obtain ⟨u, hu, far⟩ : ∃ u : ℝ, |u| ≤ 1 / 2 ∧ 1 / 2 ≤ |q.center.2 + u - p.2| := by
    rcases le_total p.2 q.center.2 with h | h
    · exact ⟨1 / 2, by norm_num, le_abs.mpr (Or.inl (by linarith))⟩
    exact ⟨-(1 / 2), by norm_num, le_abs.mpr (Or.inr (by linarith))⟩
  let v : Point := (q.center.1, q.center.2 + u)
  have hv : v ∈ q.closedTile := by
    have h {t : ℝ} (ht : |t| ≤ 1) : |u * t| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hu
    change (q.coord v).1 ∈ _ ∧ (q.coord v).2 ∈ _
    simp only [v, UnitSquare.coord, sub_self, zero_mul, zero_add, add_sub_cancel_left, neg_zero]
    exact ⟨abs_le.mp (h (Real.abs_sin_le_one _)), abs_le.mp (h (Real.abs_cos_le_one _))⟩
  refine ⟨_, q.convex_closedTile hp hv (show 0 ≤ 1 - η / 2 by linarith)
    (show 0 ≤ η / 2 by linarith) (by ring), ?_, ?_⟩
  · change |(1 - η / 2) * p.1 + η / 2 * q.center.1 - p.1| ≤ η / 2
    rw [show (1 - η / 2) * p.1 + η / 2 * q.center.1 - p.1 = η / 2 * (q.center.1 - p.1)
      by ring, abs_mul, abs_of_pos (half_pos pe)]
    exact mul_le_of_le_one_right (half_pos pe).le dx
  change |(1 - η / 2) * p.2 + η / 2 * (q.center.2 + u) - p.2| ∈ _
  rw [show (1 - η / 2) * p.2 + η / 2 * (q.center.2 + u) - p.2 =
    η / 2 * (q.center.2 + u - p.2) by ring, abs_mul, abs_of_pos (half_pos pe)]
  have up : |q.center.2 + u - p.2| ≤ 2 :=
    abs_le.mpr (by constructor <;> linarith [abs_le.mp dy, abs_le.mp hu])
  exact ⟨by linarith [mul_le_mul_of_nonneg_left far pe.le],
    by linarith [mul_le_mul_of_nonneg_left up pe.le]⟩

theorem InteriorGap.no_third (D : InteriorGap a b η p)
    (da : Disjoint q.openTile a.openTile) (db : Disjoint q.openTile b.openTile) :
    p ∉ q.closedTile := by
  intro hp
  obtain ⟨z, hz, dx, dy⟩ := traverse hp D.pos D.small
  have miss (s : UnitSquare) (dis : Disjoint q.openTile s.openTile) : z ∉ s.openTile := by
    rw [← q.closure_openTile] at hz
    exact closure_minimal dis.subset_compl_right s.isOpen_openTile.isClosed_compl hz
  have pe := D.pos
  have sm := D.small
  rcases le_abs.mp dy.1 with h | h
  · apply miss b db
    exact tile_core D.upper
      (abs_lt.mpr (by constructor <;> linarith [abs_le.mp dx, abs_le.mp D.xb]))
      (abs_lt.mpr (by constructor <;> linarith [abs_le.mp dy.2, abs_le.mp D.yb]))
  apply miss a da
  exact tile_core D.lower
    (abs_lt.mpr (by constructor <;> linarith [abs_le.mp dx, abs_le.mp D.xa]))
    (abs_lt.mpr (by constructor <;> linarith [abs_le.mp dy.2, abs_le.mp D.ya]))

end SquarePacking.WastedSpace.SharpWaste.Charging
