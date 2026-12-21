module

public import SquarePacking.CubePacking.Sixteen.Charges
public import SquarePacking.CubePacking.Seventeen.Vertices

/-! # Assigning a role to each tile in a side-three packing -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen

open Seventeen Finset
set_option linter.concreteInstances false

/-- Roles in physical coordinates. Record the endpoint of a group even
if both endpoints qualify. Paired tiles use at least two face centres. -/
inductive Role
  | centre
  | corner (v : Vertex)
  | group (v : Vertex) (i : Direction)
  | arrow (v : Vertex) (i : Direction)
  | assigned (e : Edge) (f : Face)
  | paired (e : Edge)
  | double

abbrev front : View := (0, 0)

def Role.holds (q : UnitCube) : Role → Prop
  | .centre => mids q = ∅ ∧ Central q
  | .corner v => mids q = ∅ ∧ tripleAt q v ∧ patch v ⊆ q.closedTile
  | .group v i => mids q = {edge v i} ∧ tripleAt q v
  | .arrow v i => mids q = {edge v i} ∧ pointsTo front v i q ∧ ¬fullEnd front (edge v i) q
  | .assigned e f => mids q = {e} ∧ incident e f ∧ takesFace front e f q ∧
      ¬fullEnd front e q ∧ (∀ v i, edge v i = e → ¬pointsTo front v i q)
  | .paired e => mids q = {e} ∧ several front q
  | .double => (mids q).card = 2

private theorem single_role [Orientation.Cover] [FaceTest.Cover]
    (roles : RoleGeometry) (q : UnitCube) (inside : q.closedTile ⊆ container 3)
    (e : Edge) (one : mids q = {e}) : ∃ r, Role.holds q r := by
  have idCorner : ∀ v, cornerAt front v = v := by decide +kernel
  have idEdge : ∀ e, edgeAt front e = e := by decide +kernel
  by_cases full : fullEnd front e q
  · obtain ⟨v, i, rfl, h⟩ := full
    exact ⟨.group v i, one, by rwa [idCorner] at h⟩
  by_cases many : several front q
  · exact ⟨.paired e, one, many⟩
  -- The mixed-tile rule gives priority to a possible arrow. This
  -- is important for the centre bounds in the single-face searches.
  by_cases aim : ∃ v i, edge v i = e ∧ pointsTo front v i q
  · obtain ⟨v,i,rfl,h⟩ := aim
    exact ⟨.arrow v i, one, h, full⟩
  push Not at aim
  obtain ⟨v, i, rfl⟩ : ∃ v i, edge v i = e :=
    ⟨base e, along e, (show ∀ e, edge (base e) (along e) = e by decide +kernel) e⟩
  have mid : mids q = {edgeAt front (edge v i)} := by rwa [idEdge]
  have face (h : ∃ j, j ≠ i ∧ takesFace front (edge v i) (side v j) q) :
      ∃ r, Role.holds q r := by
    obtain ⟨j, ne, hit⟩ := h
    exact ⟨.assigned _ _, one, ⟨v, i, j, rfl, ne.symm, rfl⟩, hit, full, aim⟩
  by_cases hw : ∃ w j, shifted w j ∈ q.closedTile
  · rcases roles.assign q front v i inside mid full many hw with h | h | h
    · exact ⟨.arrow v i, one, h, full⟩
    · exact ⟨.arrow (other v i) i, by rwa [edge_other], h, by rwa [edge_other]⟩
    · exact face h
  push Not at hw
  exact face (takesFace_of_no_shift q front v i inside mid many hw)

variable {q : Tiles}

def Allocation (q : Tiles) (r : Fin 16 → Role) : Prop := ∀ i, Role.holds (q i) (r i)

theorem Position.allocate [Orientation.Cover] [FaceTest.Cover]
    [Patch.Oblique.Certificate] [Patch.Triangle.Cover] (P : Position q)
    (roles : RoleGeometry) (few : (misses q).card ≤ 5) :
    ∃ r, Allocation q r := by
  suffices ∀ i, ∃ r, Role.holds (q i) r by
    choose r hr using this
    exact ⟨r, hr⟩
  intro i
  have bound := P.budgets.edges
  have hi := single_le_sum (f := repeated q) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold repeated at hi bound
  by_cases empty : mids (q i) = ∅
  · obtain ⟨_ | v, h⟩ := classify _ (P.contained i) empty
    · exact ⟨.centre, empty, h⟩
    · exact ⟨.corner v, empty, h.1, patch_subset (P.contained i) empty h.2⟩
  by_cases h : (mids (q i)).card = 1
  · obtain ⟨e, he⟩ := card_eq_one.mp h
    exact single_role roles _ (P.contained i) e he
  rw [← card_eq_zero] at empty
  exact ⟨.double, by change (mids (q i)).card = 2; omega⟩

namespace Role

def central : Role → ℕ
  | .centre => 1
  | _ => 0

def pair : Role → ℕ
  | .paired _ => 1
  | _ => 0

def cornerOn (f : Face) : Role → ℕ
  | .corner v => if onFace v.val f.val then 1 else 0
  | _ => 0

def groupOn (f : Face) : Role → ℕ
  | .group v i => if onFace v.val f.val && f.val / 2 != i.val then 1 else 0
  | _ => 0

def arrowOn (f : Face) : Role → ℕ
  | .arrow v i => if onFace v.val f.val && f.val / 2 != i.val then 1 else 0
  | _ => 0

def assignment (f : Face) : Role → ℕ
  | .assigned _ g => if f = g then 1 else 0
  | _ => 0

private theorem corner_total (v : Vertex) : ∑ f, cornerOn f (.corner v) = 3 := by
  decide +revert +kernel

private theorem group_total (v : Vertex) (i : Direction) :
    ∑ f, groupOn f (.group v i) = 2 := by decide +revert +kernel

private theorem arrow_total (v : Vertex) (i : Direction) :
    ∑ f, arrowOn f (.arrow v i) = 2 := by decide +revert +kernel

theorem costs {r : Role} {t : UnitCube} (hr : holds t r) :
    ((∑ f, cornerOn f r) + 3 * r.central = 3 * (if mids t = ∅ then 1 else 0)) ∧
    ((∑ f, (arrowOn f r + groupOn f r)) +
      2 * ((∑ f, assignment f r) + r.pair + ((mids t).card - 1) +
        (if mids t = ∅ then 1 else 0)) = 2) ∧
    (∑ f, assignment f r) + 2 * r.pair + 3 * r.central +
      (if (mids t).card - 1 = 0 then 0 else (faceHits t).card) ≤ (faceHits t).card := by
  classical
  cases r with
  | double =>
    have ne : mids t ≠ ∅ := by
      intro he
      have h : (mids t).card = 2 := hr
      simp [he] at h
    simp [cornerOn, arrowOn, groupOn, assignment, central, pair, show (mids t).card = 2 from hr, ne]
  | centre =>
    obtain ⟨he, hc⟩ := hr
    have h : 3 ≤ (faceHits t).card := by
      have sel (i : Direction) : ∃ f : Face, f.val / 2 = i.val ∧ f ∈ faceHits t := by
        rcases hc.2 i with hit | hit
        · exact ⟨side 0 i, by fin_cases i <;> decide, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
        · exact ⟨side 7 i, by fin_cases i <;> decide, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
      choose g hg hm using sel
      have inj : Function.Injective g :=
        fun i j eq => Fin.ext (by rw [← hg, eq, hg])
      have sub : univ.image g ⊆ faceHits t := image_subset_iff.mpr fun i _ => hm i
      simpa [card_image_of_injective _ inj, Direction] using card_le_card sub
    simpa [he, cornerOn, arrowOn, groupOn, assignment, central, pair] using h
  | corner v =>
    simp [hr.1, corner_total, arrowOn, groupOn, assignment, central, pair]
  | group v i =>
    simp [hr.1, cornerOn, arrowOn, group_total, assignment, central, pair]
  | arrow v i =>
    simp [hr.1, cornerOn, arrow_total, groupOn, assignment, central, pair]
  | assigned e f =>
    have h : 0 < (faceHits t).card :=
      card_pos.mpr ⟨faceAt front f, mem_filter.mpr ⟨mem_univ _, hr.2.2.1.1⟩⟩
    simpa [hr.1, cornerOn, arrowOn, groupOn, assignment, central, pair] using
      (show 1 ≤ (faceHits t).card from h)
  | paired e =>
    obtain ⟨he, f, g, ne, hf, hg⟩ := hr
    have sub : ({faceAt front f, faceAt front g} : Finset Face) ⊆ faceHits t :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hf⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hg⟩))
    simpa [he, cornerOn, arrowOn, groupOn, assignment, central, pair,
      (face_injective front).ne ne] using card_le_card sub

end Role

/-- Local exclusions must certify the counts of the actual roles on each
face. No global sum or conclusion about the number of owners is assumed. -/
structure FaceCounts (q : Tiles) (r : Fin 16 → Role) where
  c : Face → Charges
  corners : ∀ f, (c f).corners = ∑ i, Role.cornerOn f (r i)
  groups : ∀ f, (c f).groups = ∑ i, Role.groupOn f (r i)
  arrows : ∀ f, (c f).arrows = ∑ i, Role.arrowOn f (r i)
  assigned : ∀ f, (c f).assigned = ∑ i, Role.assignment f (r i)
  common : repeats q = 1 → onRepeat q = 0 → ∃ f, (c f).total ≤ 4

def FaceCounts.census {r : Fin 16 → Role} (a : Allocation q r) (h : FaceCounts q r) :
    Census q where
  c := h.c
  central := ∑ i, (r i).central
  pairs := ∑ i, (r i).pair
  common := h.common
  corners := by
    have hs := sum_congr (s₁ := univ) rfl (fun i _ => (Role.costs (a i)).1)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm] at hs
    simp_rw [h.corners]
    simpa [misses] using hs
  edges := by
    have hs := sum_congr (s₁ := univ) rfl (fun i _ => (Role.costs (a i)).2.1)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_comm, sum_comm (f := fun i f => Role.assignment f (r i))] at hs
    simp_rw [h.arrows, h.groups, h.assigned]
    simpa [repeats, repeated, sum_add_distrib, misses] using hs
  centres := by
    have hs := sum_le_sum (s := univ) (fun i _ => (Role.costs (a i)).2.2)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm] at hs
    simp_rw [h.assigned]
    exact hs

end SquarePacking.CubePacking.Sixteen
