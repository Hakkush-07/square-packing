module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CutChord
import Mathlib.Tactic.Linarith

/-! # Clean edges in the common frame of the high tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b j k : ℝ}

/-- The coordinates are already in the high frame. A clean edge
meets no low tile interior. No promise about cut pieces is needed. -/
structure CleanFrame (q : ι → UnitSquare) (H : Finset ι) (a b j k : ℝ) : Prop where
  ab : a ≤ b
  jk : j ≤ k
  dis : Pairwise fun i l => Disjoint (q i).openTile (q l).openTile
  high : ∀ i ∈ H, (q i).angle = 0
  clean : ∀ z ∈ (Icc a b ×ˢ Icc j k) \ (Ioo a b ×ˢ Ioo j k),
    ∀ i, z ∈ (q i).openTile → i ∈ H

def foot (Q : UnitSquare) : Point := (Q.center.1 - 1 / 2, Q.center.2 - 1 / 2)

theorem CleanFrame.box (f : CleanFrame q H a b j k) {i} (hi : i ∈ H) :
    (q i).openTile = Ioo (foot (q i)).1 ((foot (q i)).1 + 1) ×ˢ
      Ioo (foot (q i)).2 ((foot (q i)).2 + 1) := by
  ext p
  simp only [foot,UnitSquare.openTile,UnitSquare.coord,f.high i hi,mem_preimage,mem_prod,mem_Ioo,
    Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero,zero_add]
  constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> constructor <;> constructor <;> linarith

private theorem tile_connected (Q : UnitSquare) : IsPreconnected Q.openTile := by
  let U := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let g := fun p : Point => Q.verticalLine p.1 p.2
  have cg : Continuous g := by unfold g UnitSquare.verticalLine; fun_prop
  have eq : Q.openTile = g '' (U ×ˢ U) := by
    ext p
    constructor
    · exact fun hp => ⟨Q.coord p,hp,Q.verticalLine_coord p⟩
    rintro ⟨⟨u,v⟩,h,rfl⟩
    simpa only [UnitSquare.openTile,mem_preimage,g,Q.coord_verticalLine] using h
  rw [eq]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ cg.continuousOn

/-- A low tile meeting the rectangle cannot leave it without meeting an edge. -/
theorem CleanFrame.whole (f : CleanFrame q H a b j k) {i} (low : i ∉ H)
    (hit : ((Icc a b ×ˢ Icc j k) ∩ (q i).openTile).Nonempty) :
    (q i).openTile ⊆ Icc a b ×ˢ Icc j k := by
  let U := Ioo a b ×ˢ Ioo j k
  let Q := Icc a b ×ˢ Icc j k
  have interior (z) (hz : z ∈ (q i).openTile) (mem : z ∈ Q) : z ∈ U :=
    by_contra fun h => low (f.clean z ⟨mem,h⟩ i hz)
  have sub : (q i).openTile ⊆ U ∪ Qᶜ := fun z hz =>
    or_iff_not_imp_left.mpr fun h mem => h (interior z hz mem)
  obtain ⟨z,hz,atZ⟩ := hit
  intro p hp
  by_contra out
  obtain ⟨v,_,inside,away⟩ := tile_connected (q i) U Qᶜ (isOpen_Ioo.prod isOpen_Ioo)
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl sub
    ⟨z,atZ,interior z atZ hz⟩ ⟨p,hp,out⟩
  exact away (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self inside)

def frameHoles (q : ι → UnitSquare) (Q : Set Point) := Q \ ⋃ i, (q i).openTile

open scoped Classical in
def lowTiles [Fintype ι] (q : ι → UnitSquare) (H : Finset ι) (Q : Set Point) :=
  Finset.univ.filter fun i => i ∉ H ∧ (Q ∩ (q i).openTile).Nonempty

end SquarePacking.WastedSpace.SharpWaste.Gap
