module

public import SquarePacking.Deficiency.WallSequence.Sample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed labels for moving abscissas in two orders -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Sampling
open WallEndpoints (left right)

/-- An order-preserving enumeration of all distinct witnesses. -/
def points (m : ℕ) (u v : ℕ → Option ℝ) :=
  (columns m u ++ columns m v).toFinset

theorem points_card (m : ℕ) (u v : ℕ → Option ℝ) : (points m u v).card ≤ m + m := by
  have count (w : ℕ → Option ℝ) : (columns m w).length ≤ m := by
    rw [columns, Finset.length_sort]
    exact (Finset.card_eraseNone_le _).trans
      (Finset.card_image_le.trans_eq (Finset.card_range m))
  apply (List.toFinset_card_le _).trans
  rw [List.length_append]
  exact Nat.add_le_add (count u) (count v)

def extend {m n : ℕ} (u : Fin m → Option (Fin n)) (a : ℕ) : Option (Fin n) :=
  if h : a < m then u ⟨a, h⟩ else none

private theorem assign {n m : ℕ} (P : Finset ℝ) (size : P.card = n)
    {u : ℕ → Option ℝ} (inside : ∀ x ∈ columns m u, x ∈ P) :
    ∃ a : Fin m → Option (Fin n), ∀ j < m,
      (extend a j).map (fun x => ((P.orderIsoOfFin size) x).val) = u j := by
  have prepare (j : Fin m) : ∃ i : Option (Fin n),
      i.map (fun x => ((P.orderIsoOfFin size) x).val) = u j.val := by
    cases eq : u j.val with
    | none => exact ⟨none, rfl⟩
    | some x =>
      have hx := inside x (mem_columns.mpr ⟨j.val, j.isLt, eq⟩)
      refine ⟨some ((P.orderIsoOfFin size).symm ⟨x, hx⟩), ?_⟩
      rw [Option.map_some, OrderIso.apply_symm_apply]
  choose a ha using prepare
  refine ⟨a, fun j hj => ?_⟩
  simpa only [extend, dite_eq_left hj] using ha ⟨j, hj⟩

variable {c A T K α : ℝ} {q : Board c} {i : Fin 4} {m n t : ℕ}

/-- On a stabilized subsequence the numbers of cells and columns,
the skipped levels and the two cap orders are fixed. -/
structure Indexed (s : Sample q i A T K α m) (t : ℕ) (u v : Fin m → Option (Fin n)) where
  cells : Fin t ≃ ↥s.G
  x : Fin n ↪o ℝ
  mem : ∀ a, x a ∈ columns m s.u ++ columns m s.v
  left : ∀ j < m, (extend u j).map x = s.u j
  right : ∀ j < m, (extend v j).map x = s.v j

theorem index (s : Sample q i A T K α m) (nt : s.G.card = t)
    (nn : (points m s.u s.v).card = n) :
    ∃ u v : Fin m → Option (Fin n), Nonempty (Indexed s t u v) := by
  obtain ⟨u, hu⟩ := assign (u := s.u) (m := m) _ nn
    (fun x hx => List.mem_toFinset.mpr (List.mem_append_left _ hx))
  obtain ⟨v, hv⟩ := assign (u := s.v) (m := m) _ nn
    (fun x hx => List.mem_toFinset.mpr (List.mem_append_right _ hx))
  let X := (points m s.u s.v).orderIsoOfFin nn
  let x : Fin n ↪o ℝ := OrderEmbedding.ofStrictMono (fun a => (X a).val)
    (fun _ _ h => X.strictMono h)
  exact ⟨u, v, ⟨⟨(s.G.orderIsoOfFin nt).toEquiv, x,
    fun a => List.mem_toFinset.mp (X a).property, hu, hv⟩⟩⟩

namespace Indexed

variable {s : Sample q i A T K α m} {u v : Fin m → Option (Fin n)}
    (a : Indexed s t u v)

include a in
theorem order :
    (columns m (extend u) ++ columns m (extend v)).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨columns_strict .., columns_strict .., ?_⟩
  intro x hx y hy
  obtain ⟨j, hj, eq⟩ := mem_columns.mp hx
  obtain ⟨k, hk, eq'⟩ := mem_columns.mp hy
  apply a.x.lt_iff_lt.mp
  exact (List.pairwise_append.mp s.ordered).2.2 _ (mem_columns.mpr
    ⟨j, hj, by rw [← a.left j hj, eq]; rfl⟩) _ (mem_columns.mpr
    ⟨k, hk, by rw [← a.right k hk, eq']; rfl⟩)

theorem cap {j : ℕ} (hj : j < m) {x : Fin n}
    (hit : extend u j = some x ∨ extend v j = some x) :
    q.level i (a.x x) ≤ (j + 1 : ℝ) * (A / (m + 1 : ℝ)) := by
  apply s.caps j hj
  rw [← a.left j hj, ← a.right j hj]
  rcases hit with e | e
  · exact .inl (by rw [e]; rfl)
  · exact .inr (by rw [e]; rfl)

theorem mean_eq {w : Fin m → Option (Fin n)} {r : ℕ → Option ℝ}
    (eq : ∀ j < m, (extend w j).map a.x = r j) (g : ℝ → ℝ) :
    mean m (fun j => value (g ∘ a.x) (extend w j)) = mean m (fun j => value g (r j)) := by
  unfold mean
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [← eq j (Finset.mem_range.mp hj)]
  cases extend w j <;> rfl

end Indexed

end SquarePacking.Deficiency.WallSequence
