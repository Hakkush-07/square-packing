module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Overlap
public import SquarePacking.WastedSpace.SharpWaste.Charging.GapFamily
public import SquarePacking.WastedSpace.SharpWaste.Charging.PackingPatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From three consecutive centers to the two contact intervals

Read the rows in increasing physical transverse coordinate.
The middle center belongs to the lower row.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {η ρ p q B t : ℝ} {i j k : ι}

def triple (tile : ι → UnitSquare) (d : TransportDirection) (i j k : ι) : Triple :=
  ⟨d.sectionTile (tile j), d.sectionTile (tile i), d.sectionTile (tile k)⟩

theorem transverse_center (tile : ι → UnitSquare) (d : TransportDirection) (i : ι) :
    (d.sectionTile (tile i)).center.1 = transverse tile d 1 i := by
  rw [transverse, one_mul]
  cases d <;> rfl

theorem level_center (tile : ι → UnitSquare) (d : TransportDirection) (i : ι) :
    (d.sectionTile (tile i)).center.2 = level tile d i := by cases d <;> rfl

theorem row_contacts (tile : ι → UnitSquare) (d : TransportDirection)
    (pe : 0 < η) (se : η ≤ 1 / 10) (small : B ≤ η / 64) (trim : 4 * η < ρ)
    (sr : ρ ≤ 1 / 10) (one : p + q = 1)
    (left : RowState (transverse tile d 1) (level tile d) i j t q ρ (-1) B)
    (right : RowState (transverse tile d 1) (level tile d) j k t p ρ 1 B)
    (ai : (tile i).inclination ≤ B) (aj : (tile j).inclination ≤ B)
    (ak : (tile k).inclination ≤ B) :
    let T := triple tile d i j k
    let L : Contact ι := ⟨d, j, i⟩
    let R : Contact ι := ⟨d, j, k⟩
    T.Aligned η p q ∧ L.Valid tile η (T.xL q) (p - 4 * η) ∧
      R.Valid tile η (T.xR p) (q - 4 * η) := by
  intro T L R
  have fit : T.Aligned η p q := by
    refine ⟨pe, se, one, trim.trans_le right.spacing.1, trim.trans_le left.spacing.1,
      (d.abs_sectionTile_angle _).trans_le (aj.trans small),
      (d.abs_sectionTile_angle _).trans_le (ai.trans small),
      (d.abs_sectionTile_angle _).trans_le (ak.trans small), ?_, ?_, ?_, ?_⟩
    · simp only [T, triple, transverse_center]
      exact left.offset.trans (by linarith)
    · simp only [T, triple, transverse_center]
      exact right.offset.trans (by linarith)
    · simp only [T, triple, level_center]
      exact abs_le.mpr (by
        constructor <;> linarith [abs_le.mp left.first, abs_le.mp left.second])
    simp only [T, triple, level_center]
    exact abs_le.mpr (by
      constructor <;> linarith [abs_le.mp right.first, abs_le.mp right.second])
  have lo := (left.safe sr (by linarith)).1.1
  have hi := (right.safe sr (by linarith)).1.1
  exact ⟨fit, ⟨by change j ≠ i; intro e; rw [e] at lo; linarith, fit.segments.1⟩,
    ⟨by change j ≠ k; intro e; rw [e] at hi; linarith, fit.segments.2⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
