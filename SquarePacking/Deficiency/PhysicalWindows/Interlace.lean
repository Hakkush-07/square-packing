module

public import SquarePacking.Deficiency.PhysicalWindows.Edges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint end strips across several longitudinal offsets -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {q : ℕ} {H D Y : ℝ}

def shift (D : ℝ) (i : Fin q) : ℝ := i.val * D

private theorem before (pd : 0 < D) (period : (q : ℝ) * D = H)
    (i j : Fin q) {m n : ℤ} (mn : m < n) :
    shift D i + m * H + D ≤ shift D j + n * H := by
  have le : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt mn
  have h : (i.val : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
  have nn : 0 ≤ H := period ▸ mul_nonneg (Nat.cast_nonneg _) pd.le
  unfold shift
  linarith only [period, mul_le_mul_of_nonneg_right h pd.le, mul_le_mul_of_nonneg_right le nn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) pd.le]

theorem same_shift (width : 3 ≤ D) (period : (q : ℝ) * D = H)
    {i j : Fin q} {m n : ℤ} {x y : ℝ}
    (a : x = Y + shift D i + m * H) (b : y = Y + shift D j + n * H)
    (xy : x < y + 3) (yx : y < x + 3) : i = j := by
  have pd : 0 < D := by linarith
  have eq : m = n := le_antisymm
    (le_of_not_gt (fun lt => by linarith [before pd period j i lt]))
    (le_of_not_gt (fun lt => by linarith [before pd period i j lt]))
  subst n
  unfold shift at a b
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | e | gt
  · have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast lt
    linarith [mul_le_mul_of_nonneg_right h pd.le]
  · exact e
  have h : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast gt
  linarith [mul_le_mul_of_nonneg_right h pd.le]

variable {ι β : Type} {tile : ι → UnitSquare} {δ : ℝ} {S : Fin q → β → Tube tile δ}

theorem edge_parallel (width : 3 ≤ D) (period : (q : ℝ) * D = H)
    (par : ∀ i, Parallel (S i))
    (time : ∀ i j, ∃ n : ℤ, (S i j).l = Y + shift D i + n * H)
    (stop : ∀ i j, (S i j).r = (S i j).l + H)
    {u v : ℝ} (left : 0 ≤ u) (right : v ≤ H) (length : v - u ≤ 3) :
    Parallel fun a : Fin q × β =>
      part (S a.1 a.2) ((S a.1 a.2).l + u) ((S a.1 a.2).l + v) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ axis p x y
  obtain ⟨m, hm⟩ := time i a
  obtain ⟨n, hn⟩ := time j b
  have hx : p.2 ∈ Ioo ((S i a).l + u) ((S i a).l + v) := ⟨x.1, x.2.1⟩
  have hy : p.2 ∈ Ioo ((S j b).l + u) ((S j b).l + v) := ⟨y.1, y.2.1⟩
  have eq := same_shift width period hm hn (by linarith [hx.1, hy.2]) (by linarith [hy.1, hx.2])
  subst j
  have same := par i a b axis p ⟨by linarith [hx.1], by linarith [hx.2, stop i a], x.2.2⟩
    ⟨by linarith [hy.1], by linarith [hy.2, stop i b], y.2.2⟩
  rw [same]

theorem interlaced [Fintype β] {n : ℕ} {L Z : ℝ} {P : Packing (Fin n) L L}
    {S : Fin q → β → Tube P.pinwheelCompletion δ} (hl : 0 ≤ L) (pz : 0 < Z)
    (width : 3 ≤ D) (period : (q : ℝ) * D = H) (duration : 5 ≤ H)
    (par : ∀ i, Parallel (S i))
    (ab : ∀ i j, (S i j).a ≤ (S i j).b)
    (time : ∀ i j, ∃ n : ℤ, (S i j).l = Y + shift D i + n * H)
    (stop : ∀ i j, (S i j).r = (S i j).l + H) :
    (∑ i, ∑ j, edgeCost (S i j) Z) ≤ ENNReal.ofReal (2 * Z * densityFactor * P.waste) := by
  have f := edge_parallel width period par time stop (u := 0) (v := 2)
    le_rfl (by linarith) (by norm_num)
  have g := edge_parallel width period par time stop (u := H - 3) (v := H)
    (by linarith) le_rfl (by linarith)
  simp only [add_zero] at f
  simp only [← add_sub_assoc, ← stop] at g
  rw [← Fintype.sum_prod_type (fun a : Fin q × β => edgeCost (S a.1 a.2) Z)]
  exact sum_edges (S := fun a : Fin q × β => S a.1 a.2) hl pz (fun _ => ab _ _) f g

end SquarePacking.Deficiency.PhysicalWindows
