module

public import SquarePacking.WastedSpace.SharpWaste.Charging.LineError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-tile alternative on a good line

If the upper center is too high, there is a definite vacant
subinterval. Otherwise the change to the nominal interface only
affects covered points very near that interface.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ}

def topLevel (tile : ι → UnitSquare) (d : TransportDirection) (i : ι) :=
  level tile d i + 1 / 2

namespace NormalLine

variable (N : NormalLine tile d p ρ η x)
    (hi : touch tile d p x i) (hj : touch tile d p x j)
    (lt : level tile d i < level tile d j)
include N hi hj lt

theorem empty (bad : ¬ |level tile d j - level tile d i - 1| ≤ η / 16) :
    η / 64 ≤ emptyLength tile d p x := by
  obtain ⟨pitch,near,only⟩ := N.ordered hi hj lt
  have pe := N.pos
  have far : η / 16 < level tile d j - level tile d i - 1 := by
    by_contra! le
    exact bad (abs_le.mpr ⟨by linarith,le⟩)
  let t := topLevel tile d i
  let J := Icc (t + η / 32) (t + 3 * η / 64)
  have sub : J ⊆ side p.2 := by
    unfold J t topLevel
    apply Icc_subset_Icc <;> linarith [abs_le.mp near,N.small]
  have one (y) (hy : y ∈ J) : vacancy tile d (x, y) = 1 := by
    apply vacant
    intro k mem
    have a : level tile d i + 1 / 2 + η / 32 ≤ y := hy.1
    have b : y ≤ level tile d i + 1 / 2 + 3 * η / 64 := hy.2
    have hit : touch tile d p x k :=
      ⟨y, by
        obtain ⟨z,hz,m⟩ := hi
        obtain ⟨w,hw,n⟩ := hj
        have low := abs_le.mp (extent (N.tilt _ ⟨z,hz,m⟩) m).2
        have high := abs_le.mp (extent (N.tilt _ ⟨w,hw,n⟩) n).2
        exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hz,abs_le.mp hw]),mem⟩
    have u := (extent (N.tilt k hit) mem).2
    rcases only k hit with rfl | rfl <;> linarith [abs_le.mp u]
  have bound := setIntegral_mono_set (int_vacancy tile d p x)
    (ae_of_all _ fun _ => (vacancy_range ..).1) (Filter.Eventually.of_forall sub)
  apply le_trans _ bound
  rw [setIntegral_congr_fun (g := fun _ => 1) measurableSet_Icc one, setIntegral_const,
    smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
  linarith

theorem model (ne : 0 ≤ e) (nu : 0 ≤ U)
    (osc : |signedCap δ (tile j) - signedCap δ (tile i)| ≤ e)
    (y : ℝ) (hy : |y - p.2| ≤ 1 / 100) (k : ι) (m : d.physical (x, y) ∈ (tile k).openTile) :
    |signedCap δ (tile k) -
      jumpStep (topLevel tile d i) (signedCap δ (tile i)) (signedCap δ (tile j)) y| ≤
        U + spill (topLevel tile d i) η e y := by
  obtain ⟨pitch,_,only⟩ := N.ordered hi hj lt
  have hit : touch tile d p x k := ⟨y,hy,m⟩
  have u := abs_le.mp (extent (N.tilt k hit) m).2
  apply le_trans _ (le_add_of_nonneg_left nu)
  have nn := spill_nn ne (topLevel tile d i) η y
  have pe := N.pos
  unfold jumpStep
  rcases only k hit with rfl | rfl
  · split
    · simpa using nn
    · rw [abs_sub_comm,spill,indicator_of_mem]
      · exact osc
      unfold topLevel at *
      constructor <;> linarith
  split
  · rw [spill,indicator_of_mem]
    · exact osc
    unfold topLevel at *
    constructor <;> linarith
  simpa using nn

end NormalLine

end SquarePacking.WastedSpace.SharpWaste.Charging
