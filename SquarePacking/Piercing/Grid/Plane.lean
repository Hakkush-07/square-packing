module

public import SquarePacking.Piercing.Grid.Planes
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A planar piercing grid at spacing 1 / √2

For a square the absolute row sums and column sums of its frame agree.
This lets the same projection estimate handle the nearest grid plane
both near a wall and in the interior.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking CubePacking.TwentyTwo

private theorem common_width (q : UnitCube 2) (i j : Fin 2) :
    (∑ k, |q.heightRow i k|) = ∑ k, |q.heightRow k j| := by
  have hr := q.sum_sq_heightRow 0
  have hc := q.sum_sq_heightColumn 0
  have hd := q.sum_sq_heightColumn 1
  rw [Fin.sum_univ_two] at hr hc hd
  have off : |q.heightRow 0 1| = |q.heightRow 1 0| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    linarith only [hr, hc]
  have diag : |q.heightRow 0 0| = |q.heightRow 1 1| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    linarith only [hr, hd]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, off, diag, add_comm]

private theorem offset_bound (q : UnitCube 2) (j : Fin 2) :
    let w := ∑ i, |q.heightRow i j|
    w * max (1 - w / 2) (halfDiagonal / 2) ≤ 1 / 2 := by
  intro w
  rcases le_total (1 - w / 2) (halfDiagonal / 2) with h | h
  · rw [max_eq_right h]
    have hw : w ^ 2 ≤ 2 := by
      have he := q.sum_sq_heightColumn j
      unfold w
      rw [Fin.sum_univ_two] at he ⊢
      linarith only [he, sq_abs (q.heightRow 0 j), sq_abs (q.heightRow 1 j),
        sq_nonneg (|q.heightRow 0 j| - |q.heightRow 1 j|)]
    linarith only [hw, half_sq, sq_nonneg (w - 2 * halfDiagonal)]
  · rw [max_eq_left h]
    linarith only [sq_nonneg (w - 1)]

/-- An m by m grid meets every closed unit square in the stated side range. -/
theorem square_grid {m : ℕ} (hm : 1 ≤ m) {L : ℝ}
    (hl : L ≤ 2 + ((m : ℝ) - 1) / Real.sqrt 2) :
    ∃ S : Finset (HypercubePacking.Point 2), S.card ≤ m ^ 2 ∧
      ∀ q : UnitCube 2, q.closedTile ⊆ container 2 L → ∃ p ∈ S, p ∈ q.closedTile := by
  apply Grid.finite_grid
  intro q hq
  have near (i : Fin 2) : ∃ k : Fin m, |Grid.plane k - q.center i| ≤
      max (1 - (∑ j, |q.heightRow i j|) / 2) (halfDiagonal / 2) := by
    obtain ⟨s, u, hs, hu, ⟨k, hk⟩, h⟩ := Grid.signed_axis hm hl (q.height_center_bounds hq i)
    refine ⟨k, ?_⟩
    rw [hk, abs_mul, abs_neg, hs, one_mul, abs_of_nonneg hu]
    exact h.elim (fun ha => le_max_of_le_left ha) fun hb => le_max_of_le_right hb.1
  choose v hv using near
  refine ⟨v, UnitCube.mem_closedTile.mpr fun j => ?_⟩
  rw [UnitCube.coord, q.frame_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (offset_bound q j))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← common_width q i j]
  exact hv i

end SquarePacking.Piercing
