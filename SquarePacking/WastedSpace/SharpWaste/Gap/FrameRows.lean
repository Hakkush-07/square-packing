module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One pair of rows for the whole rectangle -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b l u t h ε : ℝ} {B : Set Point}

structure TestRow (q : ι → UnitSquare) (H : Finset ι) (a b l u ε : ℝ)
    (B : Set Point) (y : ℝ) : Prop where
  inside : y ∈ Icc l u
  clean : CleanRow q H a b y
  holes : volume (edgeHoles q (fun x => (x, y)) a b) ≤ ENNReal.ofReal ε
  bad : volume ((fun x => (x, y)) ⁻¹' B) ≤ ENNReal.ofReal (ε * (b - a))

structure RowPair (q : ι → UnitSquare) (H : Finset ι) (a b l u t h ε : ℝ)
    (B : Set Point) (j k : ℝ) : Prop where
  bottom : TestRow q H a b l u ε B j
  top : TestRow q H a b l u ε B k
  length : k - j = h
  strip : volume (paddedHoles q a b j k) ≤ ENNReal.ofReal (t * (ε * h) / 20)

namespace FrameBudget

variable (f : FrameBudget q H a b l u t h ε B)
include f

theorem usable_rows :
    OffLines (3 * (ε * (u - l))) (fun y => y ∈ Icc l u → TestRow q H a b l u ε B y) := by
  obtain ⟨Y,my,cy,clean⟩ := f.rule.rows f.pos (f.lines (min_le_right ..))
  have pe := f.tol
  have pl := f.height
  have pw := f.width
  have ns : 0 ≤ ε * (u - l) := by positivity
  have holes := OffLines.rows (padded_measurable ..) pe (f.sections (min_le_right ..))
  obtain ⟨Z,mz,cz,good⟩ := ((OffLines.outside my cy).both holes ns ns).both
    f.bad_rows (add_nonneg ns ns) ns
  rw [show 3 * (ε * (u - l)) = ε * (u - l) + ε * (u - l) + ε * (u - l) by ring]
  refine ⟨Z,mz,cz,?_⟩
  intro y out hy
  obtain ⟨⟨ey,small⟩,few⟩ := good y out
  refine ⟨hy,clean y hy ey ?_,(measure_mono (row_inside hy)).trans small,few⟩
  have m := f.measurable.preimage (measurable_id'.prodMk (measurable_const (a := y)))
  have room := mul_lt_of_lt_one_left pw (show ε < 1 by linarith [f.small])
  obtain ⟨x,hx,ok⟩ := (OffLines.outside m few).pick (by positivity) room
  exact ⟨x,hx,f.occupied x hx y hy ok⟩

/-- The large band sees both rows and the full padding of the strip.
It is selected together with the clean lines, before picking columns. -/
theorem pair : ∃ j k, RowPair q H a b l u t h ε B j k := by
  have pe := f.tol
  have ph := f.step
  have pl := f.height
  have pt := f.pos
  let d := ε * (u - l)
  have nd : 0 ≤ d := by unfold d; positivity
  have room : 3 * d + 3 * d + d < u - h - l := by
    have le : d ≤ 1 / 32 * (u - l) := mul_le_mul_of_nonneg_right f.small pl.le
    linarith [f.tall]
  obtain ⟨Y,my,cy,cost⟩ := buffer_area _ .horizontal (by positivity) f.broad
  have two := f.usable_rows.both (f.usable_rows.shift h) (by positivity) (by positivity)
  obtain ⟨j,hj,⟨bottom,top⟩,out⟩ := (two.both (OffLines.outside my cy)
    (by positivity) nd).pick (by positivity) room
  obtain ⟨lo,hi⟩ := hj
  refine ⟨j,j + h,bottom ⟨lo,by linarith⟩,top ⟨by linarith,by linarith⟩,by ring,?_⟩
  apply le_trans _ (cost j out)
  apply measure_mono
  intro z hz
  obtain ⟨⟨hx,⟨l',u'⟩⟩,hole⟩ := hz
  refine ⟨⟨⟨hx,⟨?_,?_⟩⟩,hole⟩,?_⟩
  · linarith
  · linarith
  change |z.2 - j| ≤ h + 10
  rw [abs_le]
  constructor <;> linarith

end FrameBudget

end SquarePacking.WastedSpace.SharpWaste.Gap
