module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameSeparation
public import SquarePacking.WastedSpace.SharpWaste.Gap.Buffers
public import SquarePacking.WastedSpace.SharpWaste.Gap.ColumnPhase
import Mathlib.Tactic.Linarith

/-! # Clean lines by averaging the nearby waste -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b l u t d : ℝ}

def paddedHoles (q : ι → UnitSquare) (a b l u : ℝ) :=
  frameHoles q (Icc (a - 10) (b + 10) ×ˢ Icc (l - 10) (u + 10))

theorem disk_coordinates {z w : Point} (hw : w ∈ disk z 10) :
    |w.1 - z.1| ≤ 10 ∧ |w.2 - z.2| ≤ 10 := by
  change dist (Complex.measurableEquivRealProd.symm w)
    (Complex.measurableEquivRealProd.symm z) < 10 at hw
  rw [dist_eq_norm] at hw
  exact ⟨(Complex.abs_re_le_norm _).trans hw.le,(Complex.abs_im_le_norm _).trans hw.le⟩

theorem in_padding {z w : Point} (hz : z ∈ Icc a b ×ˢ Icc l u)
    (hw : w ∈ frameHoles q (disk z 10)) : w ∈ paddedHoles q a b l u := by
  obtain ⟨dx,dy⟩ := disk_coordinates hw.1
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hz
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,hw.2⟩ <;> linarith [abs_le.mp dx,abs_le.mp dy]

def CleanRow (q : ι → UnitSquare) (H : Finset ι) (a b y : ℝ) :=
  ∀ x ∈ Icc a b, ∀ i, (x,y) ∈ (q i).openTile → i ∈ H

/-- Except on a set of abscissas of length at most d, meeting one high
tile anywhere on a column certifies the entire column. -/
theorem OneClass.columns (rule : OneClass q H t) (pt : 0 < t)
    (cost : ENNReal.ofReal 20 * volume (paddedHoles q a b l u) ≤
      ENNReal.ofReal t * ENNReal.ofReal d) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal d ∧
      ∀ x ∈ Icc a b, x ∉ X → (∃ y ∈ Icc l u, ∃ i ∈ H, (x,y) ∈ (q i).openTile) →
        CleanColumn q H l u x := by
  obtain ⟨X,m,c,good⟩ := buffer_area (paddedHoles q a b l u) .vertical (a := 10) pt
    (by rw [show (2 : ℝ) * 10 = 20 by norm_num]; exact cost)
  refine ⟨X,m,c,?_⟩
  rintro x hx out ⟨y,hy,i,hi,hit⟩
  let S := ({x} : Set ℝ) ×ˢ Icc l u
  have small (z) (hz : z ∈ S) : volume (frameHoles q (disk z 10)) ≤ ENNReal.ofReal t := by
    have eq : z.1 = x := hz.1
    apply le_trans _ (good x out)
    apply measure_mono
    intro w hw
    refine ⟨in_padding ⟨eq.symm ▸ hx,hz.2⟩ hw,?_⟩
    change |w.1 - x| ≤ 10
    rw [← eq]
    exact (disk_coordinates hw.1).1
  exact fun z hz => rule S (isPreconnected_singleton.prod isPreconnected_Icc) small
    ⟨(x,y),⟨rfl,hy⟩,i,hi,hit⟩ (x,z) ⟨rfl,hz⟩

theorem OneClass.rows (rule : OneClass q H t) (pt : 0 < t)
    (cost : ENNReal.ofReal 20 * volume (paddedHoles q a b l u) ≤
      ENNReal.ofReal t * ENNReal.ofReal d) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ volume Y ≤ ENNReal.ofReal d ∧
      ∀ y ∈ Icc l u, y ∉ Y → (∃ x ∈ Icc a b, ∃ i ∈ H, (x,y) ∈ (q i).openTile) →
        CleanRow q H a b y := by
  obtain ⟨Y,m,c,good⟩ := buffer_area (paddedHoles q a b l u) .horizontal (a := 10) pt
    (by rw [show (2 : ℝ) * 10 = 20 by norm_num]; exact cost)
  refine ⟨Y,m,c,?_⟩
  rintro y hy out ⟨x,hx,i,hi,hit⟩
  let S := Icc a b ×ˢ ({y} : Set ℝ)
  have small (z) (hz : z ∈ S) : volume (frameHoles q (disk z 10)) ≤ ENNReal.ofReal t := by
    have eq : z.2 = y := hz.2
    apply le_trans _ (good y out)
    apply measure_mono
    intro w hw
    refine ⟨in_padding ⟨hz.1,eq.symm ▸ hy⟩ hw,?_⟩
    change |w.2 - y| ≤ 10
    rw [← eq]
    exact (disk_coordinates hw.1).2
  exact fun z hz => rule S (isPreconnected_Icc.prod isPreconnected_singleton) small
    ⟨(x,y),⟨hx,rfl⟩,i,hi,hit⟩ (z,y) ⟨hz,rfl⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
