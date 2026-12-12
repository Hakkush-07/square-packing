module

public import SquarePacking.Piercing.Planar.Periodic.Separation

/-! # From a finite induced graph to the translation counts

For periods wider than four, each site has at most one translate in a
unit square. If both ends of an edge are selected, their shifts coincide,
since the edge has length at most √2. Thus selection of a whole simplex
is determined by selection of its vertices, even across a period boundary.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open scoped ENNReal

variable {P : PeriodicCover 2}

/-- A vertex orbit is selected if it meets the test square. -/
def selected (P : PeriodicCover 2) (q : UnitCube 2) (p : Point 2) : Prop :=
  ∃ u : P.periods, p - u.val ∈ q.closedTile

private theorem selected_iff (R : Frame) (p t : Point 2) :
    selected P (square R t) p ↔ ∃ u : P.periods, u.val + t ∈ vertexRegion R p := by
  apply exists_congr
  intro u
  rw [vertexRegion, mem_square_comm R (u.val + t), mem_square, mem_square]
  apply forall_congr'
  intro i
  simp only [project, WithLp.toLp_sub, WithLp.toLp_add, map_sub, map_add, WithLp.ofLp_sub,
    WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, sub_sub]

/-- A region with at most one relevant shift contributes zero or one. -/
private theorem count_one {W : Set (Point 2)} {t : Point 2} {A : Prop} [Decidable A]
    (unique : ∀ u v : P.periods, u.val + t ∈ W → v.val + t ∈ W → u = v)
    (hit : A ↔ ∃ u : P.periods, u.val + t ∈ W) :
    count P W t = if A then 1 else 0 := by
  unfold count
  split_ifs with h
  · obtain ⟨u, hu⟩ := hit.mp h
    rw [tsum_eq_single u, Set.indicator_of_mem hu]
    intro v hne
    exact Set.indicator_of_notMem (fun hv => hne (unique v u hv hu)) _
  · have hn (u : P.periods) : u.val + t ∉ W := fun hu => h (hit.mpr ⟨u, hu⟩)
    simp [Set.indicator_of_notMem, hn]

open Classical in
private theorem vertex_count (hw : Wide P) (R : Frame) (t p : Point 2) :
    count P (vertexRegion R p) t = if selected P (square R t) p then 1 else 0 :=
  count_one (fun _ _ => vertex_unique hw R p t) (selected_iff R p t)

namespace Mesh

variable (M : Mesh P)

open Classical in
/-- The ordinary finite Euler inequality, with an edge counted at both
incident faces. Only the finite lists of vertices and faces enter the sums. -/
def FiniteEuler : Prop :=
  ∀ q : UnitCube 2,
    let hit := selected P q
    2 + (∑ i, ∑ j, if hit (M.v i j) ∧ hit (M.v i (j + 1)) then 1 else 0) ≤
      2 * (∑ k, if hit (M.site k).val then 1 else 0) +
      2 * (∑ i, if ∀ j, hit (M.v i j) then 1 else 0 : ℕ)

open Classical in
private theorem edge_count (hw : Wide P) (R : Frame) (t : Point 2)
    (i : Fin (2 * M.n)) (j : Fin 3) :
    count P (edgeRegion R (M.v i) j) t =
      if selected P (square R t) (M.v i j) ∧ selected P (square R t) (M.v i (j + 1))
      then 1 else 0 := by
  refine count_one ?_ ?_
  · exact fun _ _ hu hv => vertex_unique hw R (M.v i j) t hu.1 hv.1
  rw [selected_iff, selected_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, v, hv⟩
    obtain rfl := M.same_shift hw i j R t hu hv
    exact ⟨u, hu, hv⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨⟨u, hu⟩, u, hv⟩

open Classical in
private theorem face_count (hw : Wide P) (R : Frame) (t : Point 2) (i : Fin (2 * M.n)) :
    count P (faceRegion R (M.v i)) t =
      if ∀ j, selected P (square R t) (M.v i j) then 1 else 0 := by
  refine count_one ?_ ?_
  · exact fun _ _ hu hv => vertex_unique hw R (M.v i 2) t hu.2 hv.2
  simp only [Fin.forall_fin_succ, selected_iff, Fin.succ_zero_eq_one, Fin.forall_fin_zero,
    and_true]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, w, hw'⟩
    obtain rfl := M.same_shift hw i 0 R t hu hv
    obtain rfl := M.same_shift hw i 1 R t hv hw'
    exact ⟨u, ⟨hu, hv⟩, hw'⟩
  · rintro ⟨u, ⟨hu, hv⟩, hw'⟩
    exact ⟨⟨u, hu⟩, ⟨u, hv⟩, u, hw'⟩

theorem induced_of_finite (hw : Wide P) (he : M.FiniteEuler) : M.InducedEuler := by
  intro θ t
  have h := Nat.cast_le (α := ℝ≥0∞) |>.mpr (he (square (rotation θ) t))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] at h
  simp only [M.edge_count hw, M.face_count hw, vertex_count hw]
  exact h

end Mesh

end SquarePacking.Piercing.Planar
