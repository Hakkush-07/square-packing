module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for low tiles inside the sampled strip -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} [Fintype ι] {q : ι → UnitSquare} {H : Finset ι}
    {a b j k t d e v h : ℝ}

/-- The exceptional columns only have to cover the height of this strip.
A column outside them can meet a low tile only if it starts in a hole. -/
theorem CleanFrame.low_count (f : CleanFrame q H a b j k)
    (rule : OneClass q H t) (pt : 0 < t)
    (cost : ENNReal.ofReal 20 * volume (paddedHoles q a b j k) ≤
      ENNReal.ofReal t * ENNReal.ofReal d)
    (bottom : volume (edgeHoles q (fun x => (x, j)) a b) ≤ ENNReal.ofReal e)
    (nd : 0 ≤ d) (ne : 0 ≤ e) :
    ((lowTiles q H (Icc a b ×ˢ Icc j k)).card : ℝ) ≤ (d + e) * (k - j) := by
  classical
  obtain ⟨X,_,size,good⟩ := rule.columns pt cost
  let T := lowTiles q H (Icc a b ×ˢ Icc j k)
  let B := edgeHoles q (fun x => (x, j)) a b
  have sub : (⋃ i ∈ T, (q i).openTile) ⊆ (X ∪ B) ×ˢ Icc j k := by
    rintro ⟨x,y⟩ hz
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp hz
    obtain ⟨low,meets⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hx,hy⟩ := f.whole low meets hit
    refine ⟨or_iff_not_imp_left.mpr fun out => ⟨hx,?_⟩,hy⟩
    intro covered
    obtain ⟨l,hl⟩ := mem_iUnion.mp covered
    exact low (good x hx out ⟨j,left_mem_Icc.mpr f.jk,l,f.row (.inl rfl) x hx l hl,hl⟩ y hy i hit)
  have area := measure_mono (μ := volume) sub
  rw [measure_biUnion_finset (fun i _ l _ ne => f.dis ne)
    (fun i _ => (q i).isOpen_openTile.measurableSet),
    show volume ((X ∪ B) ×ˢ Icc j k) = volume (X ∪ B) * volume (Icc j k) from
      Measure.prod_prod ..,Real.volume_Icc] at area
  simp only [UnitSquare.volume_openTile,Finset.sum_const,nsmul_one] at area
  have len := (measure_union_le X B).trans (add_le_add size bottom)
  have bound := area.trans (mul_le_mul_of_nonneg_right len bot_le)
  rw [← ENNReal.ofReal_add nd ne,← ENNReal.ofReal_mul (by positivity)] at bound
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (sub_nonneg.mpr f.jk))] at r
  exact r

/-- The angular factor cancels both powers of the half-period.
The bound has no dependence on the width of the rectangle. -/
theorem CleanFrame.low_error (f : CleanFrame q H a b j k)
    (rule : OneClass q H t) (pt : 0 < t) (ne : 0 ≤ e)
    (ph : 1 ≤ h) (height : k - j = h) (tilt : v * h ≤ 2) (nv : 0 ≤ v)
    (cost : ENNReal.ofReal 20 * volume (paddedHoles q a b j k) ≤
      ENNReal.ofReal t * ENNReal.ofReal (e * h))
    (bottom : volume (edgeHoles q (fun x => (x, j)) a b) ≤ ENNReal.ofReal e) :
    v ^ 2 * (lowTiles q H (Icc a b ×ˢ Icc j k)).card ≤ 8 * e := by
  have nh : 0 ≤ h := by linarith
  have count := f.low_count rule pt cost bottom (by positivity) ne
  rw [height] at count
  calc
    _ ≤ v ^ 2 * ((e * h + e) * h) := mul_le_mul_of_nonneg_left count (sq_nonneg _)
    _ ≤ v ^ 2 * ((e * h + e * h) * h) := by gcongr; exact le_mul_of_one_le_right ne ph
    _ = 2 * e * (v * h) ^ 2 := by ring
    _ ≤ 2 * e * 2 ^ 2 := by gcongr
    _ = _ := by ring

end SquarePacking.WastedSpace.SharpWaste.Gap
