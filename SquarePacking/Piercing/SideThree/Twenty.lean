module

public import SquarePacking.Piercing.SideThree.Twenty.Boxes
public import SquarePacking.Piercing.SideThree.Twenty.Profiles

/-! # Ordinary piercing at side three

Signed slab tests and the axial enumeration supply the two - face reduction.
Containment estimates and five orientation checks supply the independent inputs for the upper bound.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.SideThree.Twenty

open HypercubePacking

/-- The geometric incidence tests and enumeration send every hypothetical
19-point cover to a two-face layout by a symmetry of the side-three box. -/
def LayoutReduction : Prop :=
  ∀ S : Finset (Point 3), S.card = 19 → (∀ p ∈ S, p ∈ container 3 3) → IsUnavoidable 3 S →
    ∃ σ flip, TwoFaceLayout (S.image (normalizePoint σ flip))

private theorem pad {S : Finset (Point 3)} (hS : AxialCover S) (size : S.card ≤ 19) :
    ∃ T : Finset (Point 3), T.card = 19 ∧ (∀ p ∈ T, p ∈ container 3 3) ∧
      AxialCover T ∧ (IsUnavoidable 3 S → IsUnavoidable 3 T) := by
  classical
  let inside := S.filter (· ∈ container 3 3)
  let marks := Finset.univ.image mark
  have count : marks.card = 20 := by simp [marks, Finset.card_image_of_injective _ mark_injective]
  have enough := Finset.card_le_card (Finset.subset_union_right (s₁ := inside) (s₂ := marks))
  have few : inside.card ≤ 19 := (Finset.card_filter_le ..).trans size
  obtain ⟨T, includeInside, subset, h19⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₁ := inside) (s₂ := marks)) few (by omega)
  have inBox (p) (hp : p ∈ T) : p ∈ container 3 3 := by
    rcases Finset.mem_union.mp (subset hp) with hp | hp
    · exact (Finset.mem_filter.mp hp).2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact mark_mem_container i
  refine ⟨T, h19, inBox,?_,?_⟩
  · intro q hp hq
    obtain ⟨p, h, hit⟩ := hS q hp hq
    exact ⟨p, includeInside (Finset.mem_filter.mpr ⟨h, hq hit⟩), hit⟩
  · intro covers q hq
    obtain ⟨p, h, hit⟩ := covers q hq
    exact ⟨p, includeInside (Finset.mem_filter.mpr ⟨h, hq hit⟩), hit⟩

theorem lower (layout : LayoutReduction) : 20 ≤ closedNumber 3 3 := by
  by_contra! small
  obtain ⟨S, hS, size⟩ := closedNumber_attained 3 3
  have ax : AxialCover S := fun q _ => hS q
  obtain ⟨T, h19, inBox, covers, full⟩ := pad ax (by omega)
  obtain ⟨σ, flip, hLayout⟩ := layout T h19 inBox (full hS)
  obtain ⟨q, hp, fits, miss⟩ := parallel_escape hLayout
  obtain ⟨p, hm, hit⟩ := covers.view σ flip q hp fits
  exact miss p hm hit

theorem layoutReduction (slabs : SlabChecks) (labels : LabelChecks) : LayoutReduction := by
  intro S size _ h
  exact AxialCover.layout slabs labels (fun q _ => h q) size

theorem axial_lower (slabs : SlabChecks) (labels : LabelChecks)
    {S : Finset (Point 3)} (cover : AxialCover S) : 20 ≤ S.card := by
  by_contra! small
  obtain ⟨T, size, _, covers, _⟩ := pad cover (by omega)
  obtain ⟨σ, flip, layout⟩ := covers.layout slabs labels size
  obtain ⟨q, hp, fits, miss⟩ := parallel_escape layout
  obtain ⟨p, hm, hit⟩ := covers.view σ flip q hp fits
  exact miss p hm hit

theorem upper (centres : CenterReduction) (regions : ∀ r, RegionCovered r) :
    closedNumber 3 3 ≤ 20 := by
  apply (closedNumber_le_of_cover mark ?_).trans_eq (Fintype.card_fin 20)
  intro q fits
  by_contra! miss
  obtain ⟨r, hr⟩ := centres q fits miss
  obtain ⟨i, hit⟩ := regions r q fits hr
  exact miss i hit

theorem closedNumber_eq_twenty (layout : LayoutReduction)
    (centres : CenterReduction) (regions : ∀ r, RegionCovered r) : closedNumber 3 3 = 20 :=
  le_antisymm (upper centres regions) (lower layout)

theorem closedNumber_of_checks (slabs : SlabChecks) (labels : LabelChecks)
    (centres : CenterChecks) (widths : WidthChecks) (trees : ∀ r, RotationChecks r) :
    closedNumber 3 3 = 20 :=
  closedNumber_eq_twenty (layoutReduction slabs labels) (centres.reduction widths)
    (fun r => (trees r).covered)

/-- The restricted minimum, with the same twenty points witnessing attainment. -/
theorem axial_minimum (slabs : SlabChecks) (labels : LabelChecks)
    (centres : CenterChecks) (widths : WidthChecks) (trees : ∀ r, RotationChecks r) :
    IsLeast {n : ℕ | ∃ S : Finset (Point 3), AxialCover S ∧ S.card = n} 20 := by
  refine ⟨⟨Finset.univ.image mark,?_, by simp [Finset.card_image_of_injective _ mark_injective]⟩,?_⟩
  · intro q _ fits
    by_contra! miss
    obtain ⟨r, hr⟩ := centres.reduction widths q fits
      (fun i => miss (mark i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨i, hit⟩ := (trees r).covered q fits hr
    exact miss (mark i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hit
  · rintro _ ⟨S, hs, rfl⟩
    exact axial_lower slabs labels hs

end SquarePacking.Piercing.SideThree.Twenty
