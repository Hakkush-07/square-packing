module

public import SquarePacking.Deficiency.ColumnPitch.Exterior
public import SquarePacking.Deficiency.StripCover.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the same grid phases in the selected array and the physical strip -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k a h N : ℕ} {P : Packing (Fin n) k k}
  {D : Band P} {Y ζ : ℝ} {R : D.Room a h N Y ζ}

theorem Band.Room.physical (R : D.Room a h N Y ζ) {i : Fin n}
    (hi : i ∈ stripTiles P a h) :
    D.col i < k ∧ i ∈ D.tiles (D.col i) ∧ (P.tile i).center.2 ∈ Icc (D.l + 1) D.u := by
  obtain ⟨_, low, high⟩ := Finset.mem_filter.mp hi
  have c : (P.tile i).center.2 ∈ Icc (D.l + 1) D.u :=
    ⟨by linarith only [low, R.lower], high.trans R.upper⟩
  have s : (P.tile i).center.2 ∈ Icc (D.l - 1) (D.u + 1) :=
    ⟨by linarith only [c.1], by linarith only [c.2]⟩
  exact ⟨D.index i s, D.mem.mpr ⟨s, rfl⟩, c⟩

namespace Selection

variable (S : Selection R)

def layout : StripCover.Layout k N where
  F := S.route
  q := S.array
  m := 4 * D.m
  small := by linarith only [D.small]
  B := 3 * D.B
  nn := mul_nonneg (by norm_num) D.nB
  d := D.tiltError
  near := by
    intro j hj r hr
    rw [S.interior hj, show S.route.b (j + 1) = D.b j from pad_eq hj D.b]
    exact (D.near j hj _ (S.mem j hj r hr)).trans
      (le_add_of_nonneg_right (sq_nonneg (D.τ j)))
  left := fun r _ => S.left r
  right := fun r _ => S.right r
  disjoint := fun _ hj _ hr _ hs => S.disjoint hj hr hs
  exit := by
    intro j hj r hr
    cases j with
    | zero => rw [Nat.cast_zero]; exact S.first_exit r
    | succ j =>
      rw [S.interior hj, Nat.cast_succ]
      exact (S.faces hj hr).2
  entry := by
    intro j hj r hr
    rcases lt_or_eq_of_le hj with lt | rfl
    · rw [S.interior lt]
      exact (S.faces lt hr).1
    exact S.last_entry r
  positions := by
    intro j hj
    rcases lt_or_eq_of_le hj with lt | rfl
    · simp_rw [S.interior lt]
      exact S.bound lt
    rw [Finset.sum_eq_zero (fun r _ => by rw [(S.right r).1, (S.right r).2]; simp)]
    exact mul_nonneg (by norm_num) D.nB

/-- The same phase that produced the array works for all the physical
tiles in the block, whether or not they were selected for the array. -/
theorem physical : S.layout.Matches P a h D.col D.τ D.phaseError where
  index := fun _ hi => (R.physical hi).1
  small := fun j hj => (D.cap j hj).trans D.small
  nn := by
    intro j hj
    have nn := (D.column hj).nn
    exact add_nonneg nn (add_nonneg (D.pitchError_nn hj) nn)
  cap := fun _ hi => D.angle _ (R.physical hi).1 _ (R.physical hi).2.1
  fit := by
    intro i hi
    obtain ⟨hj, mem, _⟩ := R.physical hi
    rw [show S.layout.F.b (D.col i + 1) = D.b (D.col i) from pad_eq hj D.b]
    exact D.angle_fit hj mem
  margin := by
    intro i hi
    obtain ⟨hj, mem, _⟩ := R.physical hi
    change _ ≤ 4 * D.m
    linarith only [D.center _ hj i mem, D.cap _ hj, D.nm]
  phase := by
    intro i hi
    obtain ⟨hj, mem, band⟩ := R.physical hi
    obtain ⟨z, close⟩ := (S.pitch _ hj).fit i mem band
    refine ⟨z, ?_⟩
    rw [show S.layout.F.v (D.col i + 1) = S.v (D.col i) from pad_eq hj S.v,
      Band.phaseError, abs_le]
    have e := abs_le.mp (D.nb _ hj)
    constructor <;> linarith only [(abs_le.mp close).1, (abs_le.mp close).2, e.1, e.2]

end Selection

end SquarePacking.Deficiency.ColumnPitch
