module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Fan
public import SquarePacking.Piercing.Planar.Periodic.Faces.PairedDisks

/-! # The periodic oriented Delaunay faces

A directed edge determines its left circle. If the same circle occurs
on the right, the edge is a fan diagonal. Otherwise the two circles
induce opposite boundary edges. In either case the third vertex on
each side is unique.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

variable {P : PeriodicCover 2} {c d x y z w : Point 2}

theorem Fan.unique (h : Fan P c x y z) (k : Fan P d x y w) : z = w := by
  obtain rfl := left_center_unique h.first h.second h.third h.pos k.first k.second k.third k.pos
  by_contra zw
  have distinct := h.second.turn_ne_zero h.third k.third h.cycle.ne k.cycle.ne zw
  have rev := h.first.turn_ne_zero h.third k.third h.cycle.cycle.ne.symm
    k.cycle.cycle.ne.symm zw
  rcases h.rule with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, _⟩ <;>
    rcases k.rule with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, _⟩
  · exact distinct (le_antisymm (by rw [turn_reverse]; exact neg_nonpos.mpr (v _ h.third))
      (b _ k.third))
  · exact h.ne (a.unique u)
  · exact k.cycle.cycle.ne (u.unique a)
  · exact h.ne (u.unique a)
  · have le := b _ k.third
    have ge := v _ h.third
    rw [turn_swap] at le
    rw [turn_cycle] at ge
    exact rev (le_antisymm (neg_nonneg.mp le) ge)
  · exact k.cycle.ne (a.unique u)
  · exact h.cycle.cycle.ne (a.unique u)
  · exact h.cycle.ne (u.unique a)
  · exact zw (a.unique u)

/-- A positively oriented face of the chosen triangulation in the plane. -/
def DTriangle (P : PeriodicCover 2) (x y z : Point 2) : Prop := ∃ c, Fan P c x y z

namespace DTriangle

theorem cycle (h : DTriangle P x y z) : DTriangle P y z x :=
  h.imp fun _ f => f.cycle

theorem pos (h : DTriangle P x y z) : 0 < turn x y z := h.choose_spec.pos

theorem ne (h : DTriangle P x y z) : x ≠ y := h.choose_spec.ne

theorem vertex (h : DTriangle P x y z) : x ∈ marked P := h.choose_spec.first.1

theorem length_bound (h : DTriangle P x y z) : distanceSq x y ≤ 2 :=
  h.choose_spec.first.chord h.choose_spec.second

theorem shift (h : DTriangle P x y z) (u : P.periods) :
    DTriangle P (x + u.val) (y + u.val) (z + u.val) :=
  ⟨_, h.choose_spec.shift u⟩

theorem unique (h : DTriangle P x y z) (k : DTriangle P x y w) : z = w :=
  h.choose_spec.unique k.choose_spec

theorem opposite (hw : Wide P) (h : DTriangle P x y z) : ∃ w, DTriangle P y x w := by
  obtain ⟨c, f⟩ := h
  have chord : SharesEmptyCircle (marked P) y x :=
    ⟨f.second.1, f.first.1, c, f.second.eq f.first, f.second.2⟩
  obtain ⟨d, t, dy, dx, dt, side⟩ := left_center hw f.ne.symm chord
  suffices good : Apex P d y ∨ Apex P d x ∨ Rim P d y x by
    obtain ⟨w, face⟩ := fan_of_chord hw dy dx dt side good
    exact ⟨w, d, face⟩
  by_cases same : d = c
  · subst d
    rcases f.rule with a | b | r
    · exact Or.inr (Or.inl a.1)
    · exact Or.inl b.1
    · rw [turn_swap] at side
      exact ((neg_pos.mp side).not_ge (r.2 _ dt)).elim
  exact Or.inr (Or.inr fun _ => left_center_nonneg dy dx dt side f.second f.first same)

theorem across (hw : Wide P) (h : DTriangle P x y z) : ∃! w, DTriangle P y x w := by
  obtain ⟨w, hw'⟩ := h.opposite hw
  exact ⟨w, hw', fun _ f => f.unique hw'⟩

theorem disks (h : DTriangle P x y z) (k : DTriangle P y x w) :
    ∃ R : Frame,
      let S := localMarks P R (fun i => (x i + y i) / 2)
      let t := √(distanceSq x y)
      EmptyCircumdisk S t
        (sideHeight t (√(distanceSq x z)) (√(distanceSq y z)) (turn x y z / 2)) ∧
      EmptyCircumdisk S t
        (-sideHeight t (√(distanceSq x w)) (√(distanceSq y w)) (turn y x w / 2)) := by
  obtain ⟨_, a⟩ := h
  obtain ⟨_, b⟩ := k
  exact paired_disks a.first a.second a.third b.second b.first b.third a.pos b.pos

end DTriangle

/-- All marks are used, including those that are not fan apices.
Start at an empty diameter, then find a supporting edge ending at x. -/
theorem incident_triangle (hw : Wide P) (hx : x ∈ marked P) : ∃ y z, DTriangle P x y z := by
  obtain ⟨y, hxy, chord⟩ := incident_chord hw hx
  have xy : x ≠ y := by rintro rfl; simp [distanceSq] at hxy
  obtain ⟨c, z, cx, cy, cz, h⟩ := left_center hw xy chord
  obtain ⟨v, cv, pos, rim⟩ := prev_rim hw cx cy cz h
  obtain ⟨u, f⟩ := fan_of_chord hw cv cx cy (by rw [turn_cycle]; exact pos)
    (Or.inr (Or.inr rim))
  exact ⟨u, v, c, f.cycle⟩

/-- The directed edge relation at a vertex of the lifted triangulation. -/
def linkSites (P : PeriodicCover 2) (x : Point 2) : Set (Point 2) :=
  {y | ∃ z, DTriangle P x y z}

theorem linkSites_finite (hw : Wide P) (x : Point 2) : (linkSites P x).Finite := by
  refine (finite_sites hw x).subset ?_
  rintro y ⟨_, f⟩
  exact ⟨f.cycle.vertex, f.length_bound.trans (by norm_num)⟩

theorem linkSites_symm (hw : Wide P) (h : y ∈ linkSites P x) : x ∈ linkSites P y :=
  h.choose_spec.opposite hw

/-- Follow the face counterclockwise at x. The inverse crosses the edge
in the other direction. -/
def linkPerm (hw : Wide P) (x : Point 2) : Equiv.Perm (linkSites P x) where
  toFun y := ⟨y.property.choose, linkSites_symm hw ⟨_, y.property.choose_spec.cycle.cycle⟩⟩
  invFun z := ⟨(linkSites_symm hw z.property).choose,
    ⟨_, (linkSites_symm hw z.property).choose_spec.cycle⟩⟩
  left_inv y := Subtype.ext
    (DTriangle.unique (Exists.choose_spec _) y.property.choose_spec.cycle.cycle)
  right_inv y := Subtype.ext (DTriangle.unique (Exists.choose_spec _)
    (linkSites_symm hw y.property).choose_spec.cycle)

theorem linkPerm_face (hw : Wide P) (x : Point 2) (y : linkSites P x) :
    DTriangle P x y.val (linkPerm hw x y).val :=
  y.property.choose_spec

end SquarePacking.Piercing.Planar
