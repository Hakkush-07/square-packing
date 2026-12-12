module

public import SquarePacking.Piercing.Planar.Periodic.Equality.Lifts
public import SquarePacking.Piercing.Planar.Periodic.Assembly

/-! # Separation in the equality case

Equality in the periodic estimate makes every lifted triangle equilateral
of side one. Every nearest-neighbour segment survives the choice of fan
diagonals, since the closed disk with that diameter contains exactly its
two endpoints. Thus the edge lengths bound all pairwise distances.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

variable {P : PeriodicCover 2} {x y z : Point 2}

/-- The original oriented faces lift from the sorted mesh, with the
vertex permutation undone separately on each face. -/
theorem PeriodFaces.mesh_triangle (D : PeriodFaces P) (hw : Wide P) (ha : D.AreaBound)
    (f : DTriangle P x y z) : (D.toMesh hw ha).tri x y z := by
  obtain ⟨i, j, u, h₁, h₂⟩ := D.complete f
  have h₃ : D.v i (j + 2) + u.val = z := by
    have g := (D.atEdge i j).shift u
    rw [h₁, h₂] at g
    exact g.unique f
  let σ := vertexOrder (D.v i)
  have undo (k : Fin 3) : (D.toMesh hw ha).v i (σ.symm k) = D.v i k :=
    congrArg (D.v i) (σ.apply_symm_apply k)
  have sep : ∀ k : Fin 3, k ≠ k + 1 ∧ k + 1 ≠ k + 2 ∧ k + 2 ≠ k := by decide
  obtain ⟨a, b, c⟩ := sep j
  refine ⟨i, u, σ.symm j, σ.symm (j + 1), σ.symm (j + 2),
    σ.symm.injective.ne a, σ.symm.injective.ne b, σ.symm.injective.ne c, ?_⟩
  rw [undo, undo, undo]
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

theorem unit_delaunay (D : PeriodFaces P) (hw : Wide P) (ha : D.AreaBound)
    (he : D.EulerBound) (eq : P.cost = 2 / √3) (f : DTriangle P x y z) : unitApart x y :=
  (D.toMesh hw ha).unit_edges
    ((D.toMesh hw ha).induced_of_finite hw (D.toMesh_euler hw ha he)) eq (D.mesh_triangle hw ha f)

/-- Every nearest neighbour is joined to the site by an edge, even if
several neighbours attain the same minimum distance. -/
theorem nearest_link (hw : Wide P) (hx : x ∈ marked P) (hy : y ∈ marked P) (hxy : x ≠ y)
    (best : ∀ z ∈ marked P, 0 < distanceSq x z → distanceSq x y ≤ distanceSq x z) :
    y ∈ linkSites P x := by
  let m : Point 2 := fun i => (x i + y i) / 2
  have rad : distanceSq x m = distanceSq y m := by unfold distanceSq m; ring
  have outside (z) (hz : z ∈ marked P) (xz : x ≠ z) (yz : y ≠ z) :
      distanceSq x m < distanceSq z m := by
    have h := best z hz (distanceSq_pos xz)
    have pos := distanceSq_pos yz
    unfold distanceSq at h pos
    unfold distanceSq m
    linarith only [h, pos]
  have mx : OnEmpty P m x := by
    refine ⟨hx, fun z hz => ?_⟩
    rcases eq_or_ne x z with rfl | xz
    · exact le_rfl
    rcases eq_or_ne y z with rfl | yz
    · exact rad.le
    exact (outside z hz xz yz).le
  have my : OnEmpty P m y := ⟨hy, fun z hz => rad.symm.trans_le (mx.2 z hz)⟩
  obtain ⟨c, z, cx, cy, cz, side⟩ := left_center hw hxy ⟨hx, hy, m, rad, mx.2⟩
  have cm : c ≠ m := by
    have xz : x ≠ z := by rintro rfl; simp [turn] at side
    have yz : y ≠ z := by rintro rfl; simp [turn, mul_comm] at side
    intro eq
    exact (outside z cz.1 xz yz).ne (eq ▸ cx.eq cz)
  have rim : Rim P c x y := fun _ => left_center_nonneg cx cy cz side mx my cm
  obtain ⟨w, t⟩ := fan_of_chord hw cx cy cz side (Or.inr (Or.inr rim))
  exact ⟨w, c, t⟩

theorem unit_separation (hw : Wide P)
    (units : ∀ ⦃x y z⦄, DTriangle P x y z → unitApart x y)
    (hx : x ∈ marked P) (hy : y ∈ marked P) (hxy : x ≠ y) : 1 ≤ distanceSq x y := by
  obtain ⟨w, hw', pos, best⟩ := nearest_other hw x
  have xw : x ≠ w := by rintro rfl; simp [distanceSq] at pos
  obtain ⟨_, f⟩ := nearest_link hw hx hw' xw best
  have len : distanceSq x w = 1 := units f
  exact len.symm.trans_le (best y hy (distanceSq_pos hxy))

end SquarePacking.Piercing.Planar
