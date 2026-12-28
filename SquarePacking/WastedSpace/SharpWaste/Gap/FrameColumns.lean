module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameRows
public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common set of columns after both rows have been fixed -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι}
    {a b l u t h ε j k x y : ℝ} {B : Set Point}

structure TestColumn (q : ι → UnitSquare) (H : Finset ι) (a b l u ε : ℝ)
    (B : Set Point) (j k x : ℝ) : Prop where
  inside : x ∈ Icc a b
  clean : CleanColumn q H l u x
  holes : volume (edgeHoles q (Prod.mk x) l u) ≤ ENNReal.ofReal ε
  bottom : (x, j) ∉ B
  top : (x, k) ∉ B

theorem FrameBudget.usable_columns (f : FrameBudget q H a b l u t h ε B)
    (r : RowPair q H a b l u t h ε B j k) :
    OffLines (4 * (ε * (b - a))) (fun x => x ∈ Icc a b → TestColumn q H a b l u ε B j k x) := by
  obtain ⟨X,mx,cx,clean⟩ := f.rule.columns f.pos (f.lines (min_le_left ..))
  have ns := mul_nonneg f.tol.le f.width.le
  have holes := OffLines.columns (padded_measurable ..) f.tol (f.sections (min_le_left ..))
  have bot := OffLines.outside
    (f.measurable.preimage (measurable_id'.prodMk measurable_const)) r.bottom.bad
  have top := OffLines.outside
    (f.measurable.preimage (measurable_id'.prodMk measurable_const)) r.top.bad
  obtain ⟨Z,mz,cz,good⟩ := ((OffLines.outside mx cx).both holes ns ns).both
    (bot.both top ns ns) (add_nonneg ns ns) (add_nonneg ns ns)
  rw [show 4 * (ε * (b - a)) = ε * (b - a) + ε * (b - a) +
    (ε * (b - a) + ε * (b - a)) by ring]
  refine ⟨Z,mz,cz,?_⟩
  intro z out hz
  obtain ⟨⟨ez,small⟩,bot,top⟩ := good z out
  exact ⟨hz,clean z hz ez ⟨j,r.bottom.inside,f.occupied z hz j r.bottom.inside bot⟩,
    (measure_mono (column_inside hz)).trans small,bot,top⟩

theorem RowPair.frame (r : RowPair q H a b l u t h ε B j k)
    (dis : Pairwise fun i m => Disjoint (q i).openTile (q m).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) (nh : 0 ≤ h)
    (left : TestColumn q H a b l u ε B j k x)
    (right : TestColumn q H a b l u ε B j k y) (xy : x ≤ y) :
    CleanFrame q H x y j k := by
  have jk := sub_nonneg.mp (r.length.symm ▸ nh : 0 ≤ k - j)
  refine ⟨xy,jk,dis,high,?_⟩
  rintro ⟨s,z⟩ ⟨⟨hs,hz⟩,edge⟩ i hi
  change s ∈ Icc x y at hs
  change z ∈ Icc j k at hz
  have row := Icc_subset_Icc left.inside.1 right.inside.2 hs
  have col := Icc_subset_Icc r.bottom.inside.1 r.top.inside.2 hz
  rcases hs.1.eq_or_lt with eq|lt
  · subst s; exact left.clean z col i hi
  rcases hs.2.eq_or_lt with eq|gt
  · subst s; exact right.clean z col i hi
  rcases hz.1.eq_or_lt with eq|lo
  · subst z; exact r.bottom.clean s row i hi
  rcases hz.2.eq_or_lt with eq|up
  · subst z; exact r.top.clean s row i hi
  exact False.elim (edge ⟨⟨lt,gt⟩,lo,up⟩)

theorem RowPair.substrip (r : RowPair q H a b l u t h ε B j k)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    volume (paddedHoles q x y j k) ≤ ENNReal.ofReal (t * (ε * h) / 20) := by
  apply le_trans _ r.strip
  apply measure_mono
  exact sdiff_subset_sdiff_left (prod_mono
    (Icc_subset_Icc (sub_le_sub_right hx.1 _) (add_le_add_left hy.2 _)) Subset.rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
