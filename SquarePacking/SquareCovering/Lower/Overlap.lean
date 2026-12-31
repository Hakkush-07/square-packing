module

public import SquarePacking.Geometry.EdgeContact
import all SquarePacking.Geometry.GapPersistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Overlap along a limiting contact

Reuse the moving face graphs from the packing argument. Here coverage
rules out a gap, so the graphs are in the reverse order. Their open strip
belongs to both tiles, even if the rest of the cover has high multiplicity.
The tiles need only be disjoint in the limit. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology Interval

namespace SquarePacking.SquareCovering

/-- `FacingGap` only uses the area between its edge graphs. Reversing the
two indices bounds an overlap by exactly the same area estimate. -/
theorem eventually_overlap {ι : Type*} [Finite ι] {tile : ℕ → ι → UnitSquare}
    {Q : ι → UnitSquare} {D : Set Point} (hD : IsOpen D) {i k : ι} (hik : i ≠ k)
    (hseg : SharesSegment D (Q i) (Q k))
    (ht : ∀ a, Tendsto (fun j => (tile j a).parameters) atTop (𝓝 (Q a).parameters))
    (hlim : Pairwise fun a b => Disjoint (Q a).openTile (Q b).openTile)
    (cover : ∀ j, D ⊆ ⋃ a, (tile j a).closedTile) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ᶠ j in atTop, ∃ G : FacingGap (tile j k) (tile j i)
      (D ∩ ((tile j i).openTile ∩ (tile j k).openTile)), G.length = ℓ := by
  obtain ⟨m, hm, s, t, H⟩ := hseg.exists_alignedContact (hlim hik)
  let A := (Q i).turn s
  let B := (Q k).turn t
  let a (j : ℕ) := (tile j i).turn s
  let b (j : ℕ) := (tile j k).turn t
  let F := UnitSquare.mk m A.angle
  let X (z : Point) := F.verticalLine z.1 z.2
  let f j := faceGraph (a j) F (1 / 2)
  let g j := faceGraph (b j) F (-(1 / 2))
  have hX : Tendsto X (𝓝 0) (𝓝 m) := by
    have h : Continuous X := by unfold X UnitSquare.verticalLine; fun_prop
    simpa [X, F, UnitSquare.verticalLine] using h.tendsto 0
  have hXj := (tendsto_fst.prodMk (hX.comp tendsto_snd)).eventually
    (H.eventually_neighborhood ht hlim hD hm)
  have ha : Tendsto (fun j => (a j).parameters) atTop (𝓝 A.parameters) :=
    UnitSquare.tendsto_turn (ht i) s
  have hb : Tendsto (fun j => (b j).parameters) atTop (𝓝 B.parameters) :=
    UnitSquare.tendsto_turn (ht k) t
  obtain ⟨ℓ, hℓ, hstrip⟩ := exists_interval_between_graphs
    (P := fun j z => ContactNeighborhood (tile j) i k (a j) (b j) D (X z)) hXj
    (f := fun j => (f j).height) (g := fun j => (g j).height)
    (tendsto_faceGraph_height (F := F) (ha.comp tendsto_fst) rfl H.lower_normal tendsto_snd)
    (tendsto_faceGraph_height (F := F) (hb.comp tendsto_fst)
      H.parallel.symm H.upper_normal tendsto_snd)
  have hca := (tendsto_relative_axes (F := F) ha rfl).1
  have hcb := (tendsto_relative_axes (F := F) hb H.parallel.symm).1
  refine ⟨ℓ, hℓ, ?_⟩
  filter_upwards [hstrip, hca.eventually (lt_mem_nhds zero_lt_one),
    hcb.eventually (lt_mem_nhds zero_lt_one)] with j hs ca cb
  have horder (x : ℝ) (hx : x ∈ Icc 0 ℓ) : (g j).height x ≤ (f j).height x := by
    by_contra! gap
    let y := ((f j).height x + (g j).height x) / 2
    have hf : (f j).height x < y := by dsimp [y]; linarith
    have hg : y < (g j).height x := by dsimp [y]; linarith
    have hN := hs x hx y (by rw [uIcc_of_le gap.le]; exact ⟨hf.le, hg.le⟩)
    obtain ⟨z, hz⟩ := mem_iUnion.mp (cover j hN.inside)
    rcases eq_or_ne z i with rfl | hzi
    · have hl : X (x, y) ∈ (a j).closedTile := by simpa [a] using hz
      exact ((faceGraph_comparisons (a j) F _ x y ca).2.mpr hf).not_ge hl.2.2
    rcases eq_or_ne z k with rfl | hzk
    · have hu : X (x, y) ∈ (b j).closedTile := by simpa [b] using hz
      exact ((faceGraph_comparisons (b j) F _ x y cb).1.mpr hg).not_ge hu.2.1
    exact hN.excluded z hzi hzk hz
  refine ⟨⟨F, g j, f j, ℓ, hℓ, horder 0 (left_mem_Icc.mpr hℓ.le),
    horder ℓ (right_mem_Icc.mpr hℓ.le), ?_, ?_, ?_⟩, rfl⟩
  · exact ((tile j k).orientation_turn t).symm.trans (faceGraph_orientation (b j) F _ cb.ne')
  · exact ((tile j i).orientation_turn s).symm.trans (faceGraph_orientation (a j) F _ ca.ne')
  · rintro p ⟨hx, hyg, hyf⟩
    let x := (F.coord p).1
    let y := (F.coord p).2
    have hN := hs x hx y (by rw [uIcc_of_ge (horder x hx)]; exact ⟨hyg.le, hyf.le⟩)
    have hl : X (x, y) ∈ (a j).openTile := ⟨hN.lower_tangent, hN.lower_normal,
      (faceGraph_comparisons (a j) F _ x y ca).1.mpr hyf⟩
    have hu : X (x, y) ∈ (b j).openTile := ⟨hN.upper_tangent,
      (faceGraph_comparisons (b j) F _ x y cb).2.mpr hyg, hN.upper_normal⟩
    have hp : X (x, y) = p := F.verticalLine_coord p
    rw [hp] at hN hl hu
    exact ⟨hN.inside, by simpa [a] using hl, by simpa [b] using hu⟩

end SquarePacking.SquareCovering
