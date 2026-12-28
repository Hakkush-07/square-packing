module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FirstEntry
import Mathlib.Tactic.Linarith

/-! # A common backward test at the end of an ordinary block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Only the gains in the final part of an ordinary block matter here.
This works even with resets. Increase m by the cost of the block. -/
theorem terminal_core {l ε x m : ℝ} {n : ℕ} (J : ℕ → Set ℝ) (step : ℕ → Step ε)
    (pe : 0 ≤ ε)
    (intervals : ∀ i ≤ n, OrdConnected (J i))
    (gain : ∀ i < n, volume (arrivals J i) ≤ ENNReal.ofReal (step i).gain)
    (fine : l + ∑ i ∈ Finset.range n, ((step i).cost + (step i).error) < m)
    (inside : Icc (x - l - m) (x + 2 * l + m) ⊆ J n)
    {i : ℕ} (h : i ≤ n) (near : ↑(n - i) * ε ≤ l) :
    Icc (x - l) (x + 2 * l) ⊆ J i := by
  let A := Finset.Ico i n
  have sub : A ⊆ Finset.range n := fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have gainSum : ∑ j ∈ A, (step j).gain < m := by
    have g : (∑ j ∈ A, (step j).gain) ≤
        ∑ j ∈ A, (ε + ((step j).cost + (step j).error)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have ht : (step j).duration ≤ ε := by unfold Step.duration; split <;> linarith
      linarith only [(step j).gain_le pe,ht]
    have sum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (step j).cost + (step j).error)
      sub (fun j _ _ => add_nonneg (step j).nonneg (step j).tolerance)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      show A.card = n - i from Nat.card_Ico _ _] at g
    linarith
  have diff : volume (J n \ J i) < ENNReal.ofReal m := by
    have incl : J n \ J i ⊆ ⋃ j ∈ A, arrivals J j :=
      fun _ hz => between_steps J h hz.2 hz.1
    refine (measure_mono incl).trans_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
    refine (Finset.sum_le_sum fun j hj => gain _ (Finset.mem_range.mp (sub hj))).trans_lt ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (step j).positive)]
    have pm := lt_of_le_of_lt (Finset.sum_nonneg (s := A) (fun j _ => (step j).positive)) gainSum
    exact (ENNReal.ofReal_lt_ofReal_iff pm).mpr gainSum
  rintro z ⟨zl,zr⟩
  refine core (A := J n) ?_ (intervals _ h) diff
  rintro y ⟨yl,yr⟩
  exact inside ⟨by linarith,by linarith⟩

/-- An extra margin of three window lengths suffices on a regular growth block. -/
theorem terminal_slab {l ε x : ℝ} {n : ℕ} (J : ℕ → Set ℝ) (step : ℕ → Step ε)
    (pl : 0 < l) (pe : 0 ≤ ε)
    (intervals : ∀ i ≤ n, OrdConnected (J i))
    (gain : ∀ i < n, volume (arrivals J i) ≤ ENNReal.ofReal (step i).gain)
    (fine : ε + ∑ i ∈ Finset.range n, ((step i).cost + (step i).error) ≤ l / 6)
    (inside : Icc (x - 3 * l) (x + 4 * l) ⊆ J n)
    {i : ℕ} (h : i ≤ n) (near : ↑(n - i) * ε ≤ l) :
    Icc (x - l) (x + 2 * l) ⊆ J i := by
  apply terminal_core (m := 2 * l) J step pe intervals gain (by linarith) _ h near
  rintro z ⟨a,b⟩
  exact inside ⟨by linarith,by linarith⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
