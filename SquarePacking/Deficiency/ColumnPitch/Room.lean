module

public import SquarePacking.Deficiency.ColumnPitch.Errors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting the translated height window inside the band

All bounds here use the original data. The spare height pays for the
sum of the absolute travels and every endpoint adjustment. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k : ℕ} {P : Packing (Fin n) k k}

/-- Extend physically indexed data by zero on the two grid columns. -/
def pad (k : ℕ) (f : ℕ → ℝ) (i : ℕ) := if 0 < i ∧ i ≤ k then f (i - 1) else 0

@[simp] theorem pad_left (k : ℕ) (f : ℕ → ℝ) : pad k f 0 = 0 := by simp [pad]

@[simp] theorem pad_right (k : ℕ) (f : ℕ → ℝ) : pad k f (k + 1) = 0 := by simp [pad]

theorem pad_eq {j : ℕ} (hj : j < k) (f : ℕ → ℝ) : pad k f (j + 1) = f j := by
  simp [pad, hj]

namespace Band

variable (D : Band P) {j : ℕ}

/-- A small positive floor also allows an exactly upright pair. -/
def allowance (ζ : ℝ) (i : ℕ) := ζ + pad k D.cost i + pad k D.cost (i + 1)

def travelBound (ζ : ℝ) :=
  ∑ i ∈ Finset.range (k + 1), (|pad k D.b i| + 6 * D.allowance ζ i)

theorem pad_nn (i : ℕ) : 0 ≤ pad k D.cost i := by
  rw [pad]
  split
  · rename_i h
    exact D.cost_nn (by omega)
  exact le_rfl

theorem allowance_pos {ζ : ℝ} (pos : 0 < ζ) (i : ℕ) : 0 < D.allowance ζ i :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg pos (D.pad_nn i)) (D.pad_nn (i + 1))

theorem cost_left {ζ : ℝ} (pos : 0 < ζ) (hj : j < k) : D.cost j ≤ D.allowance ζ j := by
  rw [allowance, pad_eq hj]
  exact le_add_of_nonneg_left (add_nonneg pos.le (D.pad_nn j))

theorem cost_right {ζ : ℝ} (pos : 0 < ζ) (hj : j < k) :
    D.cost j ≤ D.allowance ζ (j + 1) := by
  rw [allowance, pad_eq hj]
  exact (le_add_of_nonneg_left pos.le).trans (le_add_of_nonneg_right (D.pad_nn _))

/-- The physical block and the array window each need a buffer.
The origin Y is for the window before any translation. -/
structure Room (D : Band P) (a h N : ℕ) (Y ζ : ℝ) : Prop where
  lower : D.l + 2 ≤ a
  upper : (a : ℝ) + h + 1 ≤ D.u
  positive : 0 < ζ
  tiny : ∀ i, 42 * D.allowance ζ i ≤ 1
  bottom : D.l + 3 + D.travelBound ζ ≤ Y
  top : Y + D.travelBound ζ + N + 3 ≤ D.u

/-- The phases are obtained from the single-line estimate in each column. -/
def Pitched (D : Band P) (v : ℕ → ℝ) : Prop :=
  ∀ j < k, Pitch P (D.tiles j) D.l D.u (D.b j) (v j) (D.pitchError j)

namespace Room

variable {D} {a h N : ℕ} {Y ζ : ℝ} (R : D.Room a h N Y ζ)
include R

theorem small (hj : j < k) : D.pitchError j < 1 / 4 := by
  have h := (D.le_cost hj).trans (D.cost_left R.positive hj)
  linarith only [h, R.tiny j]

theorem phases : ∃ v, D.Pitched v := by
  have room : D.l + 2 ≤ D.u := by
    linarith only [R.lower, R.upper, Nat.cast_nonneg (α := ℝ) h]
  have pitch (i : ℕ) (hi : i < k) :
      ∃ v, Pitch P (D.tiles i) D.l D.u (D.b i) v (D.pitchError i) :=
    (D.column hi).pitch ((D.le_pitchError hi).trans_lt (R.small hi)) room
  choose! v hv using pitch
  exact ⟨v, hv⟩

def route (v : ℕ → ℝ) : Route where
  Y := Y
  v := pad k v
  b := pad k D.b
  ε := D.allowance ζ
  pos := D.allowance_pos R.positive
  tiny := R.tiny

theorem distance (v : ℕ → ℝ) {i : ℕ} (hi : i ≤ k + 1) :
    |(R.route v).base i - Y| ≤ D.travelBound ζ :=
  ((R.route v).distance i).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hi) (fun j _ _ => add_nonneg (abs_nonneg _)
      (mul_nonneg (by norm_num) (D.allowance_pos R.positive j).le)))

end Room

end Band

/-- Label z has nominal entry height v + z + 1/2. -/
def label (F : Route) (i r : ℕ) : ℤ := (r : ℤ) - ⌊F.v i - F.base i⌋ - 1

theorem label_height (F : Route) (i r : ℕ) :
    F.base i + Window.center (F.phase i) r = F.v i + (label F i r : ℝ) + 1 / 2 := by
  rw [F.nominal]
  unfold label
  push_cast
  ring

theorem Band.Room.window {D : Band P} {a h N j r : ℕ} {Y ζ : ℝ}
    (R : D.Room a h N Y ζ) (v : ℕ → ℝ) (hj : j < k) (hr : r ≤ N) :
    let z := label (R.route v) (j + 1) r
    D.l + 2 ≤ v j + z ∧ v j + z + 2 ≤ D.u := by
  let F := R.route v
  have hv : F.v (j + 1) = v j := pad_eq hj v
  have eq := label_height F (j + 1) r
  rw [hv, Window.center] at eq
  have lo : 0 ≤ F.phase (j + 1) := Int.fract_nonneg _
  have up : F.phase (j + 1) < 1 := Int.fract_lt_one _
  have rn : (r : ℝ) ≤ N := by exact_mod_cast hr
  have dist := abs_le.mp (R.distance v (i := j + 1) (by omega))
  intro z
  constructor <;> linarith only [lo, up, rn, Nat.cast_nonneg (α := ℝ) r, eq, dist.1, dist.2,
    R.bottom, R.top]

end SquarePacking.Deficiency.ColumnPitch
