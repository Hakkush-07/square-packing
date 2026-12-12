module

public import SquarePacking.Piercing.Planar.Periodic.Faces.FaceArea
public import SquarePacking.Piercing.Planar.Periodic.Incidence
public import SquarePacking.Piercing.Planar.Periodic.Faces.Star

/-! # The faces in a period have total area at most the cell area

Different circles are separated by the difference of squared distances.
Faces of one circle share a fan apex. The sectors at this apex distinguish
their directed edges even when the circle has more than three sites.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

variable {P : PeriodicCover 2} {x y z p a b e c d : Point 2}

private theorem Fan.strict_side (f : Fan P c x y z) (dp : OnEmpty P d a)
    (hcd : c ≠ d) (hp : p ∈ openFace x y z) :
    distanceSq a d - distanceSq x c < powerDiff c d p := by
  obtain ⟨_, _, _, hu, hv, hw, hsum, rfl⟩ := hp
  exact f.first.powerDiff_triangle_gt f.second f.third dp f.pos.ne' hcd hu hv hw hsum

theorem Fan.center_eq_of_intersection (f : Fan P c x y z) (g : Fan P d a b e)
    (hp : p ∈ openFace x y z) (hq : p ∈ openFace a b e) : c = d := by
  by_contra ne
  have h := f.strict_side g.first ne hp
  have k := g.strict_side f.first (Ne.symm ne) hq
  unfold powerDiff at h k
  linarith only [h, k]

private theorem apex_index (v : Fin 3 → Point 2)
    (f : Fan P c (v 0) (v 1) (v 2)) (hp : p ∈ openFace (v 0) (v 1) (v 2)) :
    ∃ j, Apex P c (v j) ∧ p ∈ openFace (v j) (v (j + 1)) (v (j + 2)) := by
  rcases f.rule with ⟨ap, _⟩ | ⟨ap, _⟩ | ⟨ap, _⟩
  · exact ⟨0, ap, hp⟩
  · rw [openFace_cycle] at hp
    exact ⟨1, ap, hp⟩
  · rw [openFace_cycle, openFace_cycle (v 1)] at hp
    exact ⟨2, ap, hp⟩

private theorem common_next (hw : Wide P) (f : DTriangle P x y z)
    (g : DTriangle P a b e) (h : x = a) (hp : p ∈ openFace x y z)
    (hq : p ∈ openFace a b e) : y = b := by
  subst a
  exact DTriangle.wedge_unique hw f g (turn_positive_of_mem_openFace f.pos hp)
    (turn_second_of_mem_openFace f.pos hp) (turn_positive_of_mem_openFace g.pos hq)
    (turn_second_of_mem_openFace g.pos hq)

namespace PeriodFaces

/-- Among all translates of the representative faces, at most one
contains a given point in its interior. -/
theorem openFace_unique (D : PeriodFaces P) (hw : Wide P) {i j : FaceIndex P}
    {u v : P.periods} (hp : p ∈ openFace (D.v i 0 + u.val) (D.v i 1 + u.val) (D.v i 2 + u.val))
    (hq : p ∈ openFace (D.v j 0 + v.val) (D.v j 1 + v.val) (D.v j 2 + v.val)) :
    i = j ∧ u = v := by
  obtain ⟨c, f⟩ := (D.face i).shift u
  obtain ⟨d, g⟩ := (D.face j).shift v
  have hcd := f.center_eq_of_intersection g hp hq
  subst d
  obtain ⟨k, first, hp'⟩ := apex_index (fun k => D.v i k + u.val) f hp
  obtain ⟨l, second, hq'⟩ := apex_index (fun l => D.v j l + v.val) g hq
  have hx := first.unique second
  have hy := common_next hw ((D.atEdge i k).shift u) ((D.atEdge j l).shift v) hx hp' hq'
  obtain ⟨hi, _, hu⟩ := D.unique hx hy
  exact ⟨hi, hu⟩

theorem area_bound (D : PeriodFaces P) (hw : Wide P) : D.AreaBound := by
  let W (i : FaceIndex P) := openFace (D.v i 0) (D.v i 1) (D.v i 2)
  have size (i : FaceIndex P) : area (D.v i) = (volume (W i)).toReal := by
    change |turn (D.v i 0) (D.v i 1) (D.v i 2)| / 2 = _
    rw [abs_of_pos (D.face i).pos]
    exact (area_openFace (D.face i).pos).symm
  unfold AreaBound
  simp only [size]
  refine sum_area_le_cell W (fun _ => measurable_openFace _ _ _) ?_
  intro i j u v t hp hq
  have move (i : FaceIndex P) (u : P.periods) (h : u.val + t ∈ W i) :
      t ∈ openFace (D.v i 0 + (-u).val) (D.v i 1 + (-u).val) (D.v i 2 + (-u).val) := by
    have k := (openFace_add (x := D.v i 0) (y := D.v i 1) (z := D.v i 2)
      (p := u.val + t) (-u).val).mpr h
    simpa only [AddSubgroup.coe_neg, add_right_comm u.val t, add_neg_cancel, zero_add] using k
  obtain ⟨hi, hu⟩ := D.openFace_unique hw (move i u hp) (move j v hq)
  exact ⟨hi, neg_injective hu⟩

end PeriodFaces
end SquarePacking.Piercing.Planar
