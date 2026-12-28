module

public import SquarePacking.WastedSpace.SharpWaste.TileMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local waste budget of a square

The integral of the radius-ten waste is finite on every bounded square,
even before imposing a global waste bound on the completed packing.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*}

/-- The radius-ten uncovered area, in real units. -/
def wasteAt (tile : ι → UnitSquare) (p : Point) : ℝ :=
  (localWaste (⋃ i, (tile i).closedTile)ᶜ 10 p).toReal

theorem wasteAt_nonneg (tile : ι → UnitSquare) (p : Point) : 0 ≤ wasteAt tile p :=
  ENNReal.toReal_nonneg

theorem wasteAt_le (tile : ι → UnitSquare) (p : Point) :
    wasteAt tile p ≤ (diskArea 10).toReal :=
  ENNReal.toReal_mono (diskArea_ne_top _) (localWaste_le_diskArea ..)

theorem measurable_wasteAt (tile : ι → UnitSquare) : Measurable (wasteAt tile) :=
  (measurable_localWaste _ _).ennreal_toReal

theorem integrableOn_wasteAt (tile : ι → UnitSquare) (z : Point) (r : ℝ) :
    IntegrableOn (wasteAt tile) (box z r) :=
  (integrableOn_const (C := (diskArea 10).toReal) (compact_box z r).measure_ne_top).mono'
    (measurable_wasteAt tile).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (wasteAt_nonneg tile p)]
      exact wasteAt_le tile p)

/-- Integrated radius-ten waste on the square of half-side `r`. -/
def boxWaste (tile : ι → UnitSquare) (z : Point) (r : ℝ) : ℝ :=
  ∫ p in box z r, wasteAt tile p

theorem boxWaste_nonneg (tile : ι → UnitSquare) (z : Point) (r : ℝ) :
    0 ≤ boxWaste tile z r := integral_nonneg (wasteAt_nonneg tile)

theorem boxWaste_mono (tile : ι → UnitSquare) (z : Point) {r R : ℝ} (h : r ≤ R) :
    boxWaste tile z r ≤ boxWaste tile z R :=
  setIntegral_mono_set (integrableOn_wasteAt tile z R) (ae_of_all _ (wasteAt_nonneg tile))
    (Filter.Eventually.of_forall (box_mono z h))

theorem mem_box_iff {p z : Point} {r : ℝ} :
    p ∈ box z r ↔ |p.1 - z.1| ≤ r ∧ |p.2 - z.2| ≤ r := by
  simp only [box, mem_prod, mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> constructor <;> constructor <;> linarith

theorem disk_subset_box (z : Point) (r : ℝ) : disk z r ⊆ box z r := by
  intro p hp
  let c := Complex.equivRealProdCLM.symm
  change dist (c p) (c z) < r at hp
  rw [dist_eq_norm] at hp
  exact mem_box_iff.mpr ⟨(Complex.abs_re_le_norm (c p - c z)).trans hp.le,
    (Complex.abs_im_le_norm (c p - c z)).trans hp.le⟩

/-- Two units of buffer contain the whole of any tile meeting the inner square. -/
theorem tile_inside_box {z : Point} {r R : ℝ} (h : r + 2 ≤ R) (q : UnitSquare)
    (meet : (box z r ∩ q.closedTile).Nonempty) : q.closedTile ⊆ box z R := by
  obtain ⟨p, hp, hq⟩ := meet
  intro t ht
  have near : t ∈ disk p (1 + 1) := (dist_triangle _ _ _).trans_lt
    (add_lt_add (q.closedTile_subset_disk ht) (mem_disk_comm.mp (q.closedTile_subset_disk hq)))
  obtain ⟨hx, hy⟩ := mem_box_iff.mp (disk_subset_box _ _ near)
  obtain ⟨a, b⟩ := mem_box_iff.mp hp
  exact mem_box_iff.mpr ⟨(abs_sub_le _ p.1 _).trans (by linarith),
    (abs_sub_le _ p.2 _).trans (by linarith)⟩

end SquarePacking.WastedSpace.SharpWaste
