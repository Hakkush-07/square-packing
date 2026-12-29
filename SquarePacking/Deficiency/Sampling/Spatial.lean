module

public import SquarePacking.Deficiency.Sampling.Columns
public import SquarePacking.Deficiency.Sampling.Records
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cap bound at one strip height

Only the jump list drops interior zeros. In the mesh average a skipped
cap or a zero profile still has its original index and contributes zero.
The two sides use the same spatial path in the original tilt units.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Sampling

variable {X : Type*} {m : ℕ} {A : ℝ} {l r : ℕ → Option X} {u : X → ℝ}

def Capped (m : ℕ) (A : ℝ) (l : ℕ → Option X) (u : X → ℝ) : Prop :=
  ∀ i < m, |value u (l i)| ≤ (i + 1 : ℝ) * (A / (m + 1 : ℝ))

theorem Admissible.capped {s B : Set X} {a : X → ℝ} (hl : Admissible s B a A m l)
    (ha : 0 < A) (h : ∀ x ∈ s, x ∉ B → |u x| ≤ a x) : Capped m A l u := by
  intro i hi
  cases e : l i with
  | none => rw [value, abs_zero]; positivity
  | some x =>
    obtain ⟨inside, good, cap⟩ := hl i hi x e
    exact (h x inside good).trans cap

def squares (m : ℕ) (l : ℕ → Option X) (u : X → ℝ) :=
  mean m fun i => value u (l i) ^ 2

private theorem rescale_steps (ha : 0 < A) (p : List ℝ) (x : ℝ) :
    Real.sqrt A * OpenList.steps Real.sqrt (x / A) (p.map (· / A)) =
      OpenList.steps Real.sqrt x p := by
  induction p generalizing x with
  | nil => simp [OpenList.steps]
  | cons y p ih =>
    rw [List.map_cons, OpenList.steps, OpenList.steps, mul_add, ih,
      ← Real.sqrt_mul ha.le, ← sub_div, abs_div, abs_of_pos ha, mul_div_cancel₀ _ ha.ne']

theorem rescale_cost (ha : 0 < A) (p : List ℝ) :
    Real.sqrt A * OpenList.closedCost (p.map (· / A)) = OpenList.closedCost p := by
  have h := rescale_steps ha (p ++ [0]) 0
  rw [List.map_append, List.map_cons, List.map_nil, zero_div] at h
  exact h

variable [LinearOrder X]

/-- The nonzero values at the distinct columns, from left to right. -/
def spatial (m : ℕ) (l : ℕ → Option X) (u : X → ℝ) :=
  ((columns m l).map u).filter (fun x => x != 0)

def jumps (m : ℕ) (l r : ℕ → Option X) (u : X → ℝ) :=
  OpenList.closedCost (spatial m l u ++ spatial m r u)

theorem mem_spatial {i : ℕ} (hi : i < m) (hn : value u (l i) ≠ 0) :
    value u (l i) ∈ spatial m l u := by
  refine List.mem_filter.mpr ⟨?_, by simpa using hn⟩
  cases e : l i with
  | none => exact (hn (by rw [e, value])).elim
  | some x => exact List.mem_map.mpr ⟨x, mem_columns.mpr ⟨i, hi, e⟩, rfl⟩

private theorem scaled_area {p : List ℝ} (ha : 0 < A) (cap : Capped m A l u)
    (seen : ∀ x ∈ spatial m l u, x ∈ p) :
    squares m l u ≤ A ^ 2 * OpenList.area (p.map (· / A)) := by
  let v (i : ℕ) := value u (l i) / A
  have small (i : ℕ) (hi : i < m) : |v i| ≤ (i + 1 : ℝ) / (m + 1 : ℝ) := by
    unfold v
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    exact (cap i hi).trans_eq (by ring)
  have hit (i : ℕ) (hi : i < m) (hn : v i ≠ 0) : v i ∈ p.map (· / A) := by
    have ne : value u (l i) ≠ 0 := fun h => hn (by simp [v, h])
    exact List.mem_map.mpr ⟨_, seen _ (mem_spatial hi ne), rfl⟩
  have h := mesh_area small hit
  unfold mean v at h
  simp_rw [div_pow] at h
  rw [← Finset.sum_div, div_right_comm, div_le_iff₀ (by positivity : 0 < A ^ 2), mul_comm] at h
  exact h

/-- The A² from the squared values and 1/√A from the normalized jumps
give A√A. The right list starts at the right exterior zero. -/
theorem spatial_bound (ha : 0 < A) (left : Capped m A l u) (right : Capped m A r u) :
    squares m l u + squares m r u ≤
      A * Real.sqrt A * OpenList.coefficient * jumps m l r u := by
  let p := spatial m l u
  let q := spatial m r u
  have hl := scaled_area (p := p) ha left (fun _ h => h)
  have hr := scaled_area (p := q.reverse) ha right (fun _ h => List.mem_reverse.mpr h)
  rw [List.map_reverse] at hr
  have total := add_le_add hl hr
  rw [← mul_add] at total
  refine total.trans ((mul_le_mul_of_nonneg_left
    (OpenList.both_sides _ _) (sq_nonneg _)).trans_eq ?_)
  change _ = A * Real.sqrt A * OpenList.coefficient * OpenList.closedCost (p ++ q)
  rw [← List.map_append, ← rescale_cost ha (p ++ q)]
  calc
    _ = A * Real.sqrt A ^ 2 * OpenList.coefficient *
        OpenList.closedCost ((p ++ q).map (· / A)) := by rw [Real.sq_sqrt ha.le]; ring
    _ = _ := by ring

end SquarePacking.Deficiency.Sampling
