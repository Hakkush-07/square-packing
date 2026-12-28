module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Returns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the set of short intervals by finitely many translates
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- A return modulo one cannot carry two short widths if its
fractional part stays far enough from both endpoints of the cycle. -/
theorem short_return {u a b t η : ℝ} (la : 0 ≤ a) (sa : a < t) (lb : 0 ≤ b) (sb : b < t)
    (low : t + η ≤ u) (high : u ≤ 1 - t - η)
    (n : ℤ) (close : |b - a - (u + n)| ≤ η) : False := by
  rcases le_or_gt 0 n with h|h
  · have nn : 0 ≤ (n : ℝ) := by exact_mod_cast h
    linarith [abs_le.mp close]
  have nn : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  linarith [abs_le.mp close]

/-- A direct short-arc estimate sufficient for the regular block
count. Test m translates of a set of short widths by a step h of
either sign. The hypotheses on the finitely many shifts can be imposed
after discarding their exceptional sets. No equidistribution theorem
or uniform estimate over growing Fourier indices is needed. -/
theorem short_widths {m : ℕ} (pm : 0 < m) (a b h t η : ℝ) (small : t + η ≤ 1 / m)
    (w : ℝ → ℝ) (S : Set ℝ) (ms : MeasurableSet S) (band : S ⊆ Icc a b)
    (short : ∀ y ∈ S, 0 ≤ w y ∧ w y < t)
    (ratios : ∀ y ∈ S, ∀ j : ℕ, 0 < j → j < m → y + j * h ∈ S →
      ∃ n : ℤ, |w (y + j * h) - w y - (j / (m : ℝ) + n)| ≤ η) :
    m * volume S ≤ ENNReal.ofReal (b - a + 2 * m * |h|) := by
  let T (i : ℕ) := (fun x : ℝ => x + i * h) ⁻¹' S
  let I := Finset.range m
  have apart (i j : ℕ) (ij : i < j) (jm : j < m) : Disjoint (T i) (T j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    let y := x + i * h
    have yi : y ∈ S := hi
    have eq : y + ↑(j - i) * h = x + j * h := by
      rw [Nat.cast_sub ij.le]
      unfold y
      ring
    have yj : y + ↑(j - i) * h ∈ S := eq.symm ▸ (show x + j * h ∈ S from hj)
    obtain ⟨n,close⟩ := ratios y yi (j - i) (by omega) (by omega) yj
    have p : 0 < (m : ℝ) := by exact_mod_cast pm
    have left : 1 ≤ (↑(j - i) : ℝ) := by exact_mod_cast (show 1 ≤ j - i by omega)
    have right : (↑(j - i) : ℝ) + 1 ≤ m := by exact_mod_cast (show j - i + 1 ≤ m by omega)
    have lo := small.trans (div_le_div_of_nonneg_right left p.le)
    have up : (↑(j - i) : ℝ) / m ≤ 1 - t - η := by
      have u : (↑(j - i) : ℝ) / m + 1 / m ≤ 1 := by
        rw [← add_div,div_le_one p]
        exact right
      linarith
    exact short_return (short _ yi).1 (short _ yi).2 (short _ yj).1 (short _ yj).2 lo up n close
  have cover : (⋃ i ∈ I, T i) ⊆ Icc (a - m * |h|) (b + m * |h|) := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hx
    have sz : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
    have bound : |(i : ℝ) * h| ≤ m * |h| := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right sz (abs_nonneg _)
    have room : x + i * h ∈ Icc a b := band xi
    constructor <;> linarith [abs_le.mp bound,room.1,room.2]
  have pair : (I : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact apart i j h (Finset.mem_range.mp hj)
    exact (apart j i h (Finset.mem_range.mp hi)).symm
  have size := measure_mono (μ := volume) cover
  rw [measure_biUnion_finset pair (fun i _ => ms.preimage (measurable_id'.add measurable_const)),
    Real.volume_Icc, show b + m * |h| - (a - m * |h|) = b - a + 2 * m * |h| by ring] at size
  simpa only [T,measure_preimage_add_right,Finset.sum_const,I,Finset.card_range,nsmul_eq_mul]
    using size

end SquarePacking.WastedSpace.SharpWaste.Gap
