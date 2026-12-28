module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Persistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common lattice for the two continuations

Each of the two starting tiles determines its own approximate
unit grid. Summing pitch errors before rounding prevents the
tolerance from growing with the index.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {f : ℕ → ι} {n : ℕ} {r t p ρ σ B : ℝ}

theorem Run.grid (R : Run X Y θ f n r t p ρ σ B)
    {k : ℕ} (hk : k ≤ 1) (m : ℕ) (room : X (f k) + m ≤ r - 1) :
    ∃ j < n, |X (f j) - (X (f k) + m)| ≤ B ∧
      |Y (f j) - (t - ((-1 : ℝ) ^ k * σ) / 2)| ≤ B := by
  let e (i : ℕ) := stepError X Y ((-1) ^ i * σ) (f i) (f (i+1)) (f (i+2))
  have nn (i) : 0 ≤ e i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have total {j} (hj : j ≤ n) : (∑ i ∈ Finset.range j, e i) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => nn i)).trans R.pitch
  have before (j : ℕ) (hj : j ≤ n) (h : X (f j) < r) : j < n :=
    lt_of_le_of_ne hj (by rintro rfl; exact h.not_ge R.endPoint)
  have key (a : ℕ) (ha : X (f k) + a ≤ r - 1) :
      ∃ j < n, (-1 : ℝ) ^ j = (-1) ^ k ∧
        |X (f j) - (X (f k) + a)| ≤ ∑ i ∈ Finset.range j, e i := by
    induction a with
    | zero =>
      have kn : k ≤ n := by
        by_contra! bad
        have eq : n = 0 := by omega
        have one : k = 1 := by omega
        rw [one] at ha
        have last := R.endPoint
        rw [eq] at last
        linarith [(R.forward 0 (Nat.zero_le _)).1]
      refine ⟨k, before k kn (by push_cast at ha; linarith), rfl, ?_⟩
      simpa using (Finset.sum_nonneg (s := Finset.range k) fun i _ => nn i)
    | succ a ih =>
      push_cast at ha
      obtain ⟨j,hj,par,close⟩ := ih (by linarith)
      have b := (abs_le.mp (close.trans (total hj.le))).2
      have h1 := before (j+1) hj (by linarith [(R.forward j hj.le).2, R.small, R.narrow])
      have dx : |X (f (j+2)) - X (f j) - 1| ≤ e j := le_add_of_nonneg_right (abs_nonneg _)
      have est : |X (f (j+2)) - (X (f k) + (↑a + 1))| ≤ ∑ i ∈ Finset.range (j+2), e i := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact abs_le.mpr (by
          constructor <;> linarith only [abs_le.mp dx, abs_le.mp close, nn (j+1)])
      refine ⟨j+2, before (j+2) h1 ?_, by rw [pow_add, par]; ring, by simpa using est⟩
      linarith [(abs_le.mp (est.trans (total h1))).2, R.small, R.narrow]
  obtain ⟨j,hj,par,close⟩ := key m room
  exact ⟨j,hj,close.trans (total hj.le), by rw [← par]; exact (R.state j hj.le).first⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
