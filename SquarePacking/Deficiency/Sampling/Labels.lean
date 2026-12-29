module

public import SquarePacking.Deficiency.Sampling.Columns

/-! # Fixing the joint order before taking column limits

At a fixed mesh only finitely many patterns of skipped, repeated and
ordered columns are possible. On a subsequence the columns in its first
sample serve as fixed labels, even though their physical locations move.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Sampling

variable {X : Type*} [LinearOrder X] {m : ℕ} {l r : ℕ → Option X}

open Classical in
private def pattern (m : ℕ) (l : ℕ → Option X) : (Fin m → Bool) × (Fin m → Fin m → Bool) :=
  (fun i => decide (l i = none), fun i j => decide (l i ≤ l j))

/-- The same relabelling carries the cap choices and the distinct
columns in spatial order. It is only used on those columns. -/
def Relabel (m : ℕ) (l r : ℕ → Option X) : Prop :=
  ∃ f : X → X, (∀ i < m, (l i).map f = r i) ∧ (columns m l).map f = columns m r

private theorem relabel (h : pattern m l = pattern m r) : Relabel m l r := by
  classical
  have skip (i : ℕ) (hi : i < m) : l i = none ↔ r i = none :=
    decide_eq_decide.mp (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
  have cmp (i j : ℕ) (hi : i < m) (hj : j < m) : l i ≤ l j ↔ r i ≤ r j :=
    decide_eq_decide.mp (congrFun (congrFun (congrArg Prod.snd h) ⟨i, hi⟩) ⟨j, hj⟩)
  have pick (x : X) : ∃ y, ∀ i < m, l i = some x → r i = some y := by
    by_cases hx : x ∈ columns m l
    · obtain ⟨i, hi, ei⟩ := mem_columns.mp hx
      have nr : r i ≠ none := fun e => by simpa [ei] using (skip i hi).mpr e
      obtain ⟨y, ey⟩ := Option.ne_none_iff_exists.mp nr
      refine ⟨y, fun j hj ej => ?_⟩
      rw [ey]
      obtain ⟨z, ez⟩ := Option.ne_none_iff_exists.mp (show r j ≠ none from
        fun e => by simpa [ej] using (skip j hj).mpr e)
      have le := cmp j i hj hi
      have ge := cmp i j hi hj
      rw [ej, ei, ← ez, ← ey, Option.some_le_some, Option.some_le_some] at le ge
      rw [← ez, ← ey, le_antisymm (le.mp le_rfl) (ge.mp le_rfl)]
    · exact ⟨x, fun i hi ei => (hx (mem_columns.mpr ⟨i, hi, ei⟩)).elim⟩
  choose f hf using pick
  have eq (i : ℕ) (hi : i < m) : (l i).map f = r i := by
    cases e : l i with
    | none => exact ((skip i hi).mp e).symm
    | some x => exact (hf x i hi e).symm
  refine ⟨f, eq, ?_⟩
  have strict : ((columns m l).map f).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    refine (columns_strict m l).imp_of_mem ?_
    intro x y hx hy hxy
    obtain ⟨i, hi, ei⟩ := mem_columns.mp hx
    obtain ⟨j, hj, ej⟩ := mem_columns.mp hy
    apply lt_of_not_ge
    intro bad
    have b := (cmp j i hj hi).mpr (by
      rw [hf y j hj ej, hf x i hi ei, Option.some_le_some]
      exact bad)
    rw [ei, ej, Option.some_le_some] at b
    exact hxy.not_ge b
  have other := columns_strict m r
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.not_ge h₂.le).elim) strict other
  apply (List.perm_ext_iff_of_nodup strict.nodup other.nodup).mpr
  intro y
  rw [List.mem_map, mem_columns]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, ei⟩ := mem_columns.mp hx
    exact ⟨i, hi, hf x i hi ei⟩
  · rintro ⟨i, hi, ei⟩
    rw [← eq i hi] at ei
    cases e : l i with
    | none => simp [e] at ei
    | some x => exact ⟨x, mem_columns.mpr ⟨i, hi, e⟩, by simpa [e] using ei⟩

/-- One subsequence fixes both sides of the split at once. -/
theorem stable_labels (m : ℕ) (l r : ℕ → ℕ → Option X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      Relabel m (l (φ 0)) (l (φ k)) ∧ Relabel m (r (φ 0)) (r (φ k)) := by
  let code (k : ℕ) := (pattern m (l k), pattern m (r k))
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber code
  obtain ⟨φ, mono, hφ⟩ := Nat.exists_strictMono_subsequence (P := fun k => code k = c)
    (fun n => by
      obtain ⟨k, hk, gt⟩ := (Set.infinite_coe_iff.mp hc).exists_gt n
      exact ⟨k, gt, hk⟩)
  refine ⟨φ, mono, fun k => ?_⟩
  have h := (hφ 0).trans (hφ k).symm
  exact ⟨relabel (congrArg Prod.fst h), relabel (congrArg Prod.snd h)⟩

end SquarePacking.Deficiency.Sampling
