module

public import SquarePacking.Deficiency.Ordered.Cuts
import Mathlib.Tactic.Linarith

/-! # A single split for both coverings

Choose the first sufficiently covered prefix. The preceding suffix was
already sufficiently covered, so only one arc can be lost.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Ordered

variable {a : ℕ → Arc} {n j : ℕ} {z y η H : ℝ}

theorem measurable_missed (a : ℕ → Arc) (s : Finset ℕ) :
    MeasurableSet (missed a s) := by
  rw [missed, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun _ => (a (i + 1)).measurable_cuts.compl

private theorem near_cut (hη : 0 ≤ η) (h : separation z y ≤ η) :
    y ∈ projected (z - η) (z + η) := by
  have he := Int.fract_add_floor (y - z)
  rcases min_le_iff.mp h with h | h
  · refine ⟨-⌊y - z⌋, ?_⟩
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.fract_nonneg (y - z)], by linarith⟩
  · refine ⟨-⌊y - z⌋ - 1, ?_⟩
    rw [Int.cast_sub, Int.cast_neg, Int.cast_one]
    exact ⟨by linarith, by linarith [Int.fract_lt_one (y - z)]⟩

/-- If the prefix misses even one cut, all suffix misses lie in the
projection of a single interval of length twice the separation bound. -/
private theorem small_side (hη : 0 ≤ η)
    (h : ∀ z ∈ missed a (Finset.Ico 0 j), ∀ y ∈ missed a (Finset.Ico j n),
      separation z y ≤ η) :
    unitPeriod.real (missed a (Finset.Ico 0 j)) ≤ 2 * η ∨
      unitPeriod.real (missed a (Finset.Ico j n)) ≤ 2 * η := by
  rcases (missed a (Finset.Ico 0 j)).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · left
    rw [he, measureReal_empty]
    exact mul_nonneg zero_le_two hη
  · right
    have sub : missed a (Finset.Ico j n) ⊆ projected (z - η) (z + η) :=
      fun _ hy => near_cut hη (h z hz _ hy)
    exact (measureReal_mono sub).trans
      ((projected_width (by linarith : z - η ≤ z + η)).trans (by linarith))

private theorem lose_one (a : ℕ → Arc) (j n : ℕ) :
    unitPeriod.real (missed a (Finset.Ico (j + 1) n)) ≤
      unitPeriod.real (missed a (Finset.Ico j n)) + |(a (j + 1)).travel| := by
  have sub : missed a (Finset.Ico (j + 1) n) ⊆
      missed a (Finset.Ico j n) ∪ (a (j + 1)).cuts := by
    intro y hy
    by_cases hit : y ∈ (a (j + 1)).cuts
    · exact Or.inr hit
    left
    intro i hi
    rcases (Finset.mem_Ico.mp hi).1.eq_or_lt with rfl | h
    · exact hit
    · exact hy i (Finset.mem_Ico.mpr ⟨h, (Finset.mem_Ico.mp hi).2⟩)
  exact (measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (a (j + 1)).width))

private theorem empty_side (a : ℕ → Arc) (s : Finset ℕ) (j : ℕ) :
    unitPeriod.real (missed a s) ≤ unitPeriod.real (missed a (Finset.Ico j j)) := by
  refine measureReal_mono ?_
  simp [missed]

/-- The split only depends on the columns and the error budget. The
suffix loses at most one column, even if the first prefix is empty. -/
theorem common_split {t : ℝ} (h₀ : (a 0).tilt = 0) (h₁ : (a (n + 1)).tilt = 0)
    (hp : 0 < totalPrice a t n) (hη : 0 ≤ η)
    (hd : 2 * (totalPrice a t n - totalGain a t n) ≤ η * totalPrice a t n)
    (hH : 0 ≤ H) (hL : ∀ i < n, |(a (i + 1)).travel| ≤ H) :
    ∃ j ≤ n, unitPeriod.real (missed a (Finset.Ico 0 j)) ≤ 2 * η ∧
      unitPeriod.real (missed a (Finset.Ico j n)) ≤ 2 * η + H := by
  classical
  have sides (j : ℕ) (hj : j ≤ n) := small_side (a := a) (j := j) (n := n) hη
    (fun _ hz _ hy => le_of_mul_le_mul_right
      ((separation_bound t h₀ h₁ hj hz hy).trans hd) hp)
  have last : unitPeriod.real (missed a (Finset.Ico 0 n)) ≤ 2 * η :=
    (sides n le_rfl).elim id fun h => (empty_side a _ n).trans h
  have ex : ∃ j, unitPeriod.real (missed a (Finset.Ico 0 j)) ≤ 2 * η := ⟨n, last⟩
  have hj := Nat.find_min' ex last
  have hj' := Nat.find_spec ex
  refine ⟨Nat.find ex, hj, hj', ?_⟩
  cases he : Nat.find ex with
  | zero =>
    rw [he] at hj'
    exact (empty_side a _ 0).trans (hj'.trans (le_add_of_nonneg_right hH))
  | succ j =>
    rw [he] at hj
    have prev := Nat.find_min ex (show j < Nat.find ex by rw [he]; exact Nat.lt_succ_self _)
    have small := (sides j (Nat.le_of_succ_le hj)).resolve_left prev
    exact (lose_one a j n).trans (add_le_add small (hL j hj))

end SquarePacking.Deficiency.Ordered
