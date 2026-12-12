module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Triangulation
public import SquarePacking.Piercing.Planar.Periodic.Faces.SeparationLine
public import SquarePacking.Piercing.Planar.Periodic.Faces.Sectors

/-! # The sectors of the Delaunay faces at each mark

Distinct empty circles are separated by a line. On one circle the fan
rule keeps the diagonals out of every open sector of a chosen triangle.
These facts allow us to count the incident faces in each direction.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {x y z u a b p : Point 2}

/-- No other neighbour of `x` points into the open sector of an incident face. -/
theorem DTriangle.empty_wedge (hw : Wide P) (f : DTriangle P x y z)
    (h : u ∈ linkSites P x) (h₁ : 0 < turn x y u) (h₂ : 0 < turn x u z) : False := by
  obtain ⟨c, f⟩ := f
  obtain ⟨_, d, g⟩ := linkSites_symm hw h
  by_cases eq : c = d
  case neg => exact no_wedge f.first f.second f.third g.second g.first eq f.pos h₁ h₂
  subst d
  -- With apex x the edge yz would have to support the polygon.
  have apex : Apex P c y ∨ Apex P c z := by
    rcases f.rule with ⟨_, rim⟩ | ⟨ap, _⟩ | ⟨ap, _⟩
    · have side := rim u g.first
      rw [turn_reverse] at side
      exact ((f.first.turn_fourth f.second g.first f.third h₁ h₂).not_ge
        (neg_nonneg.mp side)).elim
    · exact Or.inl ap
    · exact Or.inr ap
  -- Neither endpoint of ux can be that apex, and ux cannot support the polygon.
  rcases g.rule with ⟨ap, _⟩ | ⟨ap, _⟩ | ⟨_, rim⟩
  · rcases apex with ay | az
    · rw [ap.unique ay] at h₁
      simp [turn, mul_comm] at h₁
    · rw [ap.unique az] at h₂
      simp [turn, mul_comm] at h₂
  · rcases apex with ay | az
    · exact f.ne (ap.unique ay)
    · exact f.cycle.cycle.ne (az.unique ap)
  · have side := rim z f.third
    rw [turn_swap] at side
    exact h₂.not_ge (neg_nonneg.mp side)

theorem linkSites_nonempty (hw : Wide P) (hx : x ∈ marked P) : Nonempty (linkSites P x) := by
  obtain ⟨y, z, f⟩ := incident_triangle hw hx
  exact ⟨⟨y, z, f⟩⟩

theorem link_rays (y z : linkSites P x) (h : turn x y z = 0) :
    y = z ∨ rayDot x y z < 0 := by
  by_cases eq : y = z
  · exact Or.inl eq
  obtain ⟨_, _, f⟩ := y.property
  obtain ⟨_, _, g⟩ := z.property
  exact Or.inr (opposite_rays f.first f.second g.first g.second f.ne g.ne
    (fun he => eq (Subtype.ext he)) h)

/-- The lifted faces around a mark partition all rays based there,
including their starting ray and excluding their ending ray. -/
theorem link_unique (hw : Wide P) (hx : x ∈ marked P) (hp : p ≠ x) :
    ∃! y : linkSites P x, 0 ≤ turn x y p ∧ 0 < turn x p (linkPerm hw x y) := by
  have : Finite (linkSites P x) := (linkSites_finite hw x).to_subtype
  have : Nonempty (linkSites P x) := linkSites_nonempty hw hx
  exact star_unique (linkPerm hw x) (fun y => (linkPerm_face hw x y).pos)
    (fun y z => (linkPerm_face hw x y).empty_wedge hw z.property) link_rays hp

/-- At each mark exactly two faces contain it as their lexicographic middle site. -/
theorem link_count (hw : Wide P) (hx : x ∈ marked P) :
    Nat.card {y : linkSites P x //
      (siteKey y.val < siteKey x ∧ siteKey x < siteKey (linkPerm hw x y).val) ∨
      (siteKey (linkPerm hw x y).val < siteKey x ∧ siteKey x < siteKey y.val)} = 2 := by
  have : Finite (linkSites P x) := (linkSites_finite hw x).to_subtype
  have : Nonempty (linkSites P x) := linkSites_nonempty hw hx
  exact star_count (linkPerm hw x) (fun y => (linkPerm_face hw x y).pos)
    (fun y z => (linkPerm_face hw x y).empty_wedge hw z.property) link_rays

theorem DTriangle.wedge_unique (hw : Wide P) (f : DTriangle P x y z) (g : DTriangle P x a b)
    (hp : 0 < turn x y p) (hq : 0 < turn x p z)
    (hr : 0 < turn x a p) (hs : 0 < turn x p b) : y = a := by
  have px : p ≠ x := by rintro rfl; simp [turn] at hp
  obtain ⟨v, _, unique⟩ := link_unique hw f.vertex px
  have first {y z : Point 2} (t : DTriangle P x y z)
      (h : 0 < turn x y p) (k : 0 < turn x p z) : y = v.val := by
    let u : linkSites P x := ⟨y, z, t⟩
    have second : (linkPerm hw x u).val = z := (linkPerm_face hw x u).unique t
    exact congrArg Subtype.val (unique u ⟨h.le, by rw [second]; exact k⟩)
  exact (first f hp hq).trans (first g hr hs).symm

end SquarePacking.Piercing.Planar
