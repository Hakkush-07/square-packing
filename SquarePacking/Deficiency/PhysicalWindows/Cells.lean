module

public import SquarePacking.Deficiency.PhysicalWindows.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating a lattice sum over a half-open offset cell -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

def cell (U H : ℝ) : Set Point := Ico 0 U ×ˢ Ico 0 H

def node (U H t : ℝ) (a : ℤ × ℤ) (z : Point) :=
  z + ((a.1 : ℝ) * U, t + a.2 * H)

theorem node_measurable (U H t : ℝ) (a : ℤ × ℤ) : Measurable (node U H t a) :=
  measurable_id.add measurable_const

variable {U H : ℝ}

private theorem which (pu : 0 < U) (x t : ℝ) (a : ℤ) :
    x - (t + a * U) ∈ Ico 0 U ↔ ⌊(x - t) / U⌋ = a := by
  rw [Int.floor_eq_iff, le_div_iff₀ pu, div_lt_iff₀ pu, mem_Ico]
  constructor <;> rintro ⟨l, r⟩ <;> constructor <;> linarith

theorem tile_cell (pu : 0 < U) (ph : 0 < H) (t : ℝ) (a : ℤ × ℤ) (x : Point) :
    x ∈ node U H t a '' cell U H ↔ (⌊x.1 / U⌋, ⌊(x.2 - t) / H⌋) = a := by
  let y : Point := (a.1 * U, t + a.2 * H)
  have image : x ∈ node U H t a '' cell U H ↔ x - y ∈ cell U H := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z + y - y ∈ _
      rwa [add_sub_cancel_right]
    exact fun h => ⟨_, h, sub_add_cancel _ _⟩
  rw [image, cell, mem_prod, Prod.fst_sub, Prod.snd_sub, Prod.ext_iff]
  have a0 := which pu x.1 0 a.1
  simp only [zero_add, sub_zero] at a0
  exact and_congr a0 (which ph x.2 t a.2)

theorem cell_mass (U H : ℝ) :
    volume (cell U H) = ENNReal.ofReal U * ENNReal.ofReal H := by
  rw [cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    sub_zero, sub_zero]

theorem lattice_integral (pu : 0 < U) (ph : 0 < H) (t : ℝ)
    {f : Point → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z in cell U H, ∑' a, f (node U H t a z)) = ∫⁻ z, f z := by
  let S := fun a => node U H t a '' cell U H
  have emb (a) : MeasurableEmbedding (node U H t a) :=
    (Homeomorph.addRight _).measurableEmbedding
  have ms (a) : MeasurableSet (S a) :=
    (emb a).measurableSet_image' (measurableSet_Ico.prod measurableSet_Ico)
  have all : ⋃ a, S a = univ := by
    ext z
    exact iff_of_true (mem_iUnion.mpr ⟨_, (tile_cell pu ph _ _ _).mpr rfl⟩) (mem_univ _)
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro i j ne
    exact disjoint_left.mpr fun z hi hj => ne (((tile_cell pu ph _ _ z).mp hi).symm.trans
      ((tile_cell pu ph _ _ z).mp hj))
  rw [lintegral_tsum (f := fun a z => f (node U H t a z))
    (fun a => (mf.comp (node_measurable U H t a)).aemeasurable)]
  have total := lintegral_iUnion (μ := volume) ms dis f
  rw [all, Measure.restrict_univ] at total
  apply Eq.trans _ total.symm
  rw [Measure.volume_eq_prod]
  exact tsum_congr fun a => (measurePreserving_add_right (volume.prod volume)
    ((a.1 : ℝ) * U, t + a.2 * H)).setLIntegral_comp_emb (emb a) f (cell U H)

end SquarePacking.Deficiency.PhysicalWindows
