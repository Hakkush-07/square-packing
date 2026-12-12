module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Tactic.Linarith

/-! # A unit square centred in a set of diameter at most one

On either intrinsic axis the vertices cannot violate opposite bounds.
Choose the positive side to contain all violations on that axis. Every
missed vertex then has strictly positive sum of its signed coordinates.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking Finset

private theorem orient {ι : Type*} (f : ι → ℝ) (h : ∀ i j, f i - f j ≤ 1) :
    ∃ s : ℝ, ∀ i, -(1 / 2) ≤ s * f i ∧ (1 / 2 < |f i| → 1 / 2 < s * f i) := by
  by_cases pos : ∃ i, 1 / 2 < f i
  · obtain ⟨k, hk⟩ := pos
    refine ⟨1, fun i => ?_⟩
    rw [one_mul, lt_abs]
    have hi := h k i
    exact ⟨by linarith, fun ha => ha.resolve_right (by linarith)⟩
  · push Not at pos
    refine ⟨-1, fun i => ?_⟩
    rw [neg_one_mul, lt_abs]
    exact ⟨neg_le_neg (pos i), fun ha => ha.resolve_left (pos i).not_gt⟩

private theorem coord_width (q : UnitCube 2) {u v : Point 2}
    (h : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≤ 1) (k : Fin 2) :
    q.coord u k - q.coord v k ≤ 1 := by
  let x : Euclidean 2 := WithLp.toLp 2 (u - v)
  have hx : ‖x‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]
    exact h
  rw [← Pi.sub_apply, UnitCube.coord, UnitCube.coord, ← map_sub, sub_sub_sub_cancel_right]
  apply (le_abs_self _).trans
  exact (PiLp.norm_apply_le (q.orientation.symm x) k).trans
    ((q.orientation.symm.norm_map x).le.trans hx)

/-- If the centre of a closed unit square is a convex combination of points
at mutual distances at most one, the square contains one of those points. -/
theorem diameter_one_hit {ι : Type*} [Fintype ι] (q : UnitCube 2) (v : ι → Point 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∑ i, w i • v i = q.center)
    (hd : ∀ i j, (v i 0 - v j 0) ^ 2 + (v i 1 - v j 1) ^ 2 ≤ 1) :
    ∃ i, v i ∈ q.closedTile := by
  by_contra! miss
  obtain ⟨s, hsx⟩ := orient (fun i => q.coord (v i) 0) (fun i j => coord_width q (hd i j) 0)
  obtain ⟨t, hsy⟩ := orient (fun i => q.coord (v i) 1) (fun i j => coord_width q (hd i j) 1)
  have pos (i) : 0 < s * q.coord (v i) 0 + t * q.coord (v i) 1 := by
    have hm : 1 / 2 < |q.coord (v i) 0| ∨ 1 / 2 < |q.coord (v i) 1| := by
      simpa only [UnitCube.mem_closedTile, Fin.forall_fin_two, not_and_or, not_le] using miss i
    rcases hm with h | h
    · linarith only [(hsx i).2 h, (hsy i).1]
    · linarith only [(hsy i).2 h, (hsx i).1]
  obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have strict : 0 < ∑ j, w j * (s * q.coord (v j) 0 + t * q.coord (v j) 1) :=
    sum_pos' (fun j _ => mul_nonneg (hw j) (pos j).le)
      ⟨i, hi, mul_pos ((hw i).lt_of_ne hn.symm) (pos i)⟩
  have centered : ∑ j, w j • q.coord (v j) = 0 := by
    simp only [UnitCube.coord, ← map_smul, ← map_sum, smul_sub, sum_sub_distrib,
      ← sum_smul, hs, hc, one_smul, sub_self, map_zero]
  have zero (k : Fin 2) : ∑ j, w j * q.coord (v j) k = 0 := by
    exact (Finset.sum_apply k univ (fun j => w j • q.coord (v j))).symm.trans
      (congrFun centered k)
  simp only [mul_add, mul_left_comm (w _) s, mul_left_comm (w _) t, sum_add_distrib,
    ← mul_sum, zero, mul_zero, add_zero, lt_self_iff_false] at strict

end SquarePacking.Piercing.Planar
