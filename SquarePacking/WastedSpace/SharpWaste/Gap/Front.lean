module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TerminalSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive width of tested anchors on a regular expansion
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- If a block gains at least two thirds of its duration in net width,
one of the two ends advances by at least a third. Reflect the abscissa
when applying the right-hand test to a left-moving end. -/
theorem advancing_end {a b l r s : ℝ} (h : 2 * b / 3 ≤ s - a - (r - l)) :
    r + b / 3 ≤ s ∨ a ≤ l - b / 3 := by
  by_cases k : r + b / 3 ≤ s
  · exact Or.inl k
  · right; linarith

/-- Geometric test for a block of duration b in units of w. The
averaging window of length b² starts outside the observed interval.
It stays high with margins on the final b² units of this same block.
Every pair from its opposite quarters satisfies the delay estimate for its actual
first visits. No monotonicity of the two endpoints is assumed. -/
theorem regular_front {b ε r : ℝ} {n : ℕ} (J : ℕ → Set ℝ) (step : ℕ → Step ε)
    (pb : 0 < b) (sb : b ≤ 1 / 48) (pe : 0 ≤ ε) (clock : n * ε = b)
    (intervals : ∀ i ≤ n, OrdConnected (J i))
    (start : J 0 ⊆ Iic r) (advance : r + b / 3 ≤ sSup (J n))
    (loss : (∑ i ∈ Finset.range n, volume (deletions J i)) < volume (J 0))
    (growth : ∀ i < n, (step i).turn = some 0)
    (gain : ∀ i < n, volume (arrivals J i) ≤ ENNReal.ofReal (step i).gain)
    (fine : ε + ∑ i ∈ Finset.range n, ((step i).cost + (step i).error) ≤ b ^ 2 / 6) :
    ∃ A : Set ℝ, MeasurableSet A ∧ volume A = ENNReal.ofReal (b/12) ∧ ∀ x ∈ A,
      Disjoint (Icc x (x+b^2)) (J 0) ∧ Icc (x-3*b^2) (x+4*b^2) ⊆ J n ∧
      (∀ i ≤ n, ↑(n - i) * ε ≤ b^2 → Icc (x - b^2) (x + 2*b^2) ⊆ J i) ∧
      ∀ u ∈ Icc 0 (b^2/4), ∀ v ∈ Icc (3*b^2/4) (b^2),
        ∃ i j : ℕ, First J (x+u) i ∧ First J (x+v) j ∧
          ∀ (z z' : ℂ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1),
            Timed b ⟨u,i*ε,z,hz⟩ ⟨v,j*ε,z',hz'⟩ := by
  have live : ¬ J 0 ⊆ changes (deletions J) n := fun sub =>
    loss.not_ge ((measure_mono sub).trans (measure_biUnion_finset_le _ _))
  obtain ⟨p,hp,alive⟩ := not_subset.mp live
  have shared (i : ℕ) (hi : i ≤ n) : p ∈ J i := survives J alive (Nat.zero_le _) hi hp
  have pr : p ≤ r := start hp
  obtain ⟨s,endpt,large⟩ := exists_lt_of_lt_csSup (show (J n).Nonempty from ⟨p,shared n le_rfl⟩)
    (show r + b / 4 < sSup (J n) by linarith)
  have small : b^2 ≤ b/48 := by nlinarith
  refine ⟨Icc (r+b/12) (r+b/6),measurableSet_Icc,?_,?_⟩
  · rw [Real.volume_Icc,show r+b/6 - (r+b/12) = b/12 by ring]
  rintro x ⟨xl,xr⟩
  have px : p ≤ x-3*b^2 := by linarith
  have fin : Icc (x-3*b^2) (x+4*b^2) ⊆ J n := by
    rintro y ⟨lo,hi⟩
    exact (intervals _ le_rfl).out (shared n le_rfl) endpt ⟨px.trans lo,by linarith⟩
  refine ⟨?_,fin,?_,?_⟩
  · rw [disjoint_left]
    rintro y ⟨lo,_⟩ hy
    linarith [show y ≤ r from start hy]
  · exact fun _ hi ht => terminal_slab J step (by positivity) pe intervals gain fine fin hi ht
  rintro u ⟨lu,hu⟩ v ⟨lv,hv⟩
  obtain ⟨i,hi,fi⟩ := first_exists J (fin (show x+u ∈ _ from ⟨by linarith,by linarith⟩))
  obtain ⟨j,hj,fj⟩ := first_exists J (fin (show x+v ∈ _ from ⟨by linarith,by linarith⟩))
  refine ⟨i,j,fi,fj,?_⟩
  intro z z' hz hz'
  have out : x+u ∉ J 0 := by
    exact fun h => (not_lt.mpr (show x + u ≤ r from start h)) (by linarith)
  have speed := first_speed J step intervals shared (by linarith : p ≤ x+u)
    (by linarith : x+u ≤ x+v) out fi fj hj growth gain
  refine ⟨hu,lv,?_,mul_nonneg (Nat.cast_nonneg _) pe,?_⟩
  · change v-u ≤ j*ε - i*ε + b^2/6
    linarith only [fine,speed]
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) pe).trans (by linarith)

end SquarePacking.WastedSpace.SharpWaste.Gap
