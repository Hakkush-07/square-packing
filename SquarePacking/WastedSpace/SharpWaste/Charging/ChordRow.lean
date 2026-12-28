module

public import SquarePacking.WastedSpace.SharpWaste.Charging.KernelMean
public import SquarePacking.WastedSpace.SharpWaste.Charging.TangentError
public import SquarePacking.WastedSpace.SharpWaste.Charging.RowContacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inner chords on a translated endpoint section

Use open intervals of length one minus twice the inclination.  Their
complement in the span is small without a sum of position errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Padded (w : ℝ → ℝ) (D M L : ℝ) : Prop extends SectionWeight w D M where
  nonneg : 0 ≤ L
  zero : ∀ x ∉ Icc 10 (D - 10), w x = 0
  slow : ∀ x y, |x - y| ≤ 3 → |w x - w y| ≤ L

variable {w : ℝ → ℝ} {D M L : ℝ}

theorem Padded.range (W : Padded w D M L) (x : ℝ) : w x ∈ Icc 0 1 := by
  by_cases h : x ∈ Icc 10 (D - 10)
  · exact W.bound x ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [W.zero _ h]
  exact ⟨le_rfl, zero_le_one⟩

theorem Padded.support (W : Padded w D M L) (x : ℝ) (hx : x ∉ Icc 0 D) : w x = 0 :=
  W.zero x fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩

theorem Padded.int (W : Padded w D M L) : Integrable w :=
  (integrable_indicator_iff measurableSet_Icc).mpr W.cont.integrableOn_Icc |>.congr
    (ae_of_all _ fun x => by
      by_cases h : x ∈ Icc 0 D
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h, W.support _ h])

variable {ι α : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {I : α → ι} {S : Finset α} {x : α → ℝ} {a t B : ℝ}

structure ChordRow (tile : ι → UnitSquare) (d : TransportDirection) (I : α → ι)
    (S : Finset α) (x : α → ℝ) (a D t B : ℝ) : Prop where
  once : Set.InjOn I S
  total : (∑ i ∈ S, (tile (I i)).inclination) ≤ B
  close : ∀ i ∈ S, |level tile d (I i) - t| ≤ 1 / 16
  sample : ∀ i ∈ S, |transverse tile d 1 (I i) - a - x i| ≤ 1
  span : ∃ l r, l ≤ r ∧ l ≤ a + 9 ∧ a + D - 9 ≤ r ∧ r - l ≤ S.card + 2 * B ∧
    ∀ i ∈ S, transverse tile d 1 (I i) ∈ Icc (l + 1 / 2) (r - 1 / 2)

def coreChord (tile : ι → UnitSquare) (d : TransportDirection) (j : ι) (u : ℝ) :=
  let c := transverse tile d 1 j - u
  let h := (tile j).inclination
  Ioo (c - 1 / 2 + h) (c + 1 / 2 - h)

namespace ChordRow

variable (R : ChordRow tile d I S x a D t B) {u y : ℝ}
include R

theorem tilt (i) (hi : i ∈ S) : (tile (I i)).inclination ≤ B :=
  (Finset.single_le_sum (f := fun j => (tile (I j)).inclination)
    (fun _ _ => UnitSquare.inclination_nonneg _) hi).trans R.total

theorem inside (tiny : B ≤ 1 / 64) (hy : |y - t| ≤ 2 / 5) (i) (hi : i ∈ S)
    (z) (hz : z ∈ coreChord tile d (I i) u) :
    d.physical (u + z, y) ∈ (tile (I i)).openTile := by
  let q := tile (I i)
  have xx : |u + z - transverse tile d 1 (I i)| < 1 / 2 - q.inclination :=
    abs_lt.mpr (by constructor <;> linarith only [hz.1, hz.2])
  have yy : |y - level tile d (I i)| < 1 / 2 - q.inclination :=
    abs_lt.mpr (by constructor <;>
      linarith only [abs_le.mp hy, abs_le.mp (R.close i hi), R.tilt i hi, tiny])
  rw [transverse, one_mul] at xx
  cases d
  · exact tile_core le_rfl xx yy
  · exact tile_core le_rfl yy xx

theorem cores (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (tiny : B ≤ 1 / 64) (hu : |u - a| ≤ 1) :
    ∃ l r, Icc 10 (D - 10) ⊆ Icc l r ∧ Cores S (fun i => coreChord tile d (I i) u)
      (fun i => 2 * (tile (I i)).inclination) l r (2 * B) := by
  obtain ⟨l,r,lr,lo,hi,len,pos⟩ := R.span
  refine ⟨l-u, r-u, Icc_subset_Icc (by linarith [abs_le.mp hu]) (by linarith [abs_le.mp hu]),
    by linarith, by linarith, ?_, fun _ _ => measurableSet_Ioo, ?_, ?_⟩
  · intro i m j n ne
    have mem := R.inside (u := u) (y := t) tiny (by simp; norm_num)
    exact disjoint_left.mpr fun z p q => disjoint_left.mp
      (hd (show I i ≠ I j from fun h => ne (R.once m n h))) (mem i m z p) (mem j n z q)
  · intro i m z hz
    have p := pos i m
    constructor <;> linarith [hz.1, hz.2, p.1, p.2, (tile (I i)).inclination_nonneg]
  intro i m
  have v := R.tilt i m
  refine ⟨by linarith [(tile (I i)).inclination_nonneg], by linarith, ?_⟩
  rw [coreChord, Real.volume_real_Ioo, max_eq_left (by linarith)]
  ring

end ChordRow

end SquarePacking.WastedSpace.SharpWaste.Charging
