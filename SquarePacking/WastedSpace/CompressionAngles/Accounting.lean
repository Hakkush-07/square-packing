module

public import SquarePacking.WastedSpace.CompressionAngles.Walls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the end tiles with and without the third tilt -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

theorem mass {θ b : ℝ} {S : Finset ℝ} (h : θ ∈ S) :
    ∑ x ∈ S, atAngle θ b x = b := by
  simp [atAngle, h]

theorem mass_nn (θ : ℝ) {b : ℝ} (h : 0 ≤ b) : 0 ≤ atAngle θ b := by
  intro x
  simp only [Pi.zero_apply, atAngle]
  split <;> first | exact h | exact le_rfl

namespace Cut

variable {e : End} (g : Cut e)

private theorem active_sum :
    (∑ j ∈ Finset.range e.W, ((e.active j).card : ℝ)) =
      (∑ j ∈ Finset.range g.N, ((e.active j).card : ℝ)) + ((e.W : ℝ) - g.N) * e.I := by
  let f (j : ℕ) : ℝ := (e.active j).card
  have eq := Finset.sum_range_add f g.N (e.W - g.N)
  rw [Nat.add_sub_of_le g.nle] at eq
  apply eq.trans
  congr 1
  calc
    _ = ∑ _j ∈ Finset.range (e.W - g.N), (e.I : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [g.late _ (Nat.le_add_right _ _)]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_sub g.nle]

/-- Summed row lengths plus the three wall areas cover every slot
outside the columns, with the cost of the cut and initial rows charged. -/
theorem free_area :
    e.W * e.h - (∑ j ∈ Finset.range e.W, ((e.active j).card : ℝ)) * e.d ≤
      g.middle + g.wallArea + e.W * (e.d - 1 + e.p) + e.J 0 := by
  have dl : 1 ≤ e.d := by linarith [e.cd, mul_le_of_le_one_left e.dp.le e.cl.le]
  have nu : (g.N : ℝ) ≤ e.W := Nat.cast_le.mpr g.nle
  have err := mul_le_mul_of_nonneg_right nu (by linarith [e.pp] : 0 ≤ e.d - 1 + e.p)
  have lin := mul_le_mul_of_nonneg_left g.le (Nat.cast_nonneg g.N)
  have h := g.row_count
  rw [g.active_sum]
  unfold wallArea areaLeft areaLower areaUpper topWidth leftWidth End.cut
  unfold End.cut at h
  push_cast at h ⊢
  linarith only [h, err, lin]

theorem walls_size {q : ℝ} (b : g.Limits q) : g.wallArea ≤ 1000 * q ^ 6 := by
  have each (X ν H : ℝ) (hx : X ≤ 64 * q ^ 2) (hν : ν ≤ e.p)
      (lo : 0 ≤ H) (hi : H ≤ e.W) :
      X * H + ν * H ^ 2 / 2 ≤ 280 * q ^ 6 := by
    rw [b.scale] at hi
    have slope : ν * H ≤ 12 * q ^ 2 := by
      linarith only [mul_le_mul hν hi lo e.pp.le,
        mul_le_mul_of_nonneg_left b.pu (sq_nonneg q)]
    have x := mul_le_mul hx hi lo (by positivity)
    linarith only [x, mul_le_mul slope hi lo (by positivity : 0 ≤ 12 * q ^ 2)]
  have le : (g.N : ℝ) ≤ e.W := Nat.cast_le.mpr g.nle
  unfold wallArea areaLeft areaLower areaUpper
  linarith only [each _ _ _ b.left.2 le_rfl (Nat.cast_nonneg _) le_rfl,
    each _ _ _ b.lower.2 g.le (Nat.cast_nonneg _) le,
    each _ _ _ b.upper.2 le_rfl (sub_nonneg.mpr le) (sub_le_self _ (Nat.cast_nonneg _)),
    show 0 ≤ q ^ 6 by positivity]

/-- All columns and middle rows contribute to the chosen list. Only
the walls may need the additional orientation. -/
theorem supply {q : ℝ} (b : g.Limits q) {A : Set ℝ} {S : Finset ℝ}
    (z : 0 ∈ S) (a : e.α ∈ S) (sub : (S : Set ℝ) ⊆ A)
    (extra : Real.arccos (1 - e.p) ∈ A) :
    ∃ P : ℝ → ℝ, 0 ≤ P ∧ e.number + g.middle ≤ ∑ θ ∈ S, P θ ∧
      Supplies A (e.f.trapezoid e.w e.h)
        (e.number + (g.middle + (g.wallArea - 3000 * q ^ 3))) P := by
  have hn : 0 ≤ e.number := by
    apply Finset.sum_nonneg
    intro i hi
    exact sub_nonneg.mpr (Nat.cast_le.mpr ((e.low i (Finset.mem_range.mp hi)).trans e.tall))
  have hm : 0 ≤ g.middle := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have zero := sub (show 0 ∈ (S : Set ℝ) from z)
  have plus := g.middle_fit.single zero |>.add (g.walls_fit b zero (sub a) extra)
    (T := g.rows ∪ g.walls) subset_union_left subset_union_right g.rows_walls
  refine ⟨atAngle e.α e.number + (atAngle 0 g.middle + 0), ?_, ?_, ?_⟩
  · rw [add_zero]
    exact add_nonneg (mass_nn _ hn) (mass_nn _ hm)
  · simp only [add_zero, Pi.add_apply, Finset.sum_add_distrib, mass a, mass z, le_refl]
  · apply (e.cols_fit.single (sub a)).add plus _ (union_subset g.rows_sub g.walls_sub) g.no_cols
    rintro x ⟨_, _, h⟩
    exact h.1

end Cut

end SquarePacking.WastedSpace.CompressionAngles
