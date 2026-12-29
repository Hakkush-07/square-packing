module

public import SquarePacking.Deficiency.ColumnPitch.Room
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting actual squares after the translations have been fixed -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k a h N : ℕ} {P : Packing (Fin n) k k}
  {D : Band P} {Y ζ : ℝ} {R : D.Room a h N Y ζ}

def height (F : Route) (i r : ℕ) := F.base i + Window.center (F.phase i) r

structure Selection (R : D.Room a h N Y ζ) where
  v : ℕ → ℝ
  pitch : D.Pitched v
  tile : ℕ → ℕ → Fin n
  mem : ∀ j < k, ∀ r ≤ N, tile j r ∈ D.tiles j
  center : ∀ j < k, ∀ r ≤ N,
    |(P.tile (tile j r)).center.2 - (height (R.route v) (j + 1) r + D.b j / 2)| ≤
      D.pitchError j

theorem Band.Room.select (R : D.Room a h N Y ζ) : Nonempty (Selection R) := by
  obtain ⟨v, hv⟩ := R.phases
  have rows (j : ℕ) (hj : j < k) (r : ℕ) (hr : r ≤ N) :
      ∃ i ∈ D.tiles j, |(P.tile i).center.2 -
        (height (R.route v) (j + 1) r + D.b j / 2)| ≤ D.pitchError j := by
    have z := R.window v hj hr
    have fit := (hv j hj).fill _ z.1 z.2
    have eq : (R.route v).v (j + 1) = v j := pad_eq hj v
    rw [height, label_height, eq]
    exact fit
  have pos : 0 < k := by
    have : (0 : ℝ) < k := by
      linarith only [D.bottom, D.top, R.lower, R.upper, Nat.cast_nonneg (α := ℝ) h]
    exact_mod_cast this
  have : Nonempty (Fin n) := ⟨(rows 0 pos 0 (Nat.zero_le _)).choose⟩
  choose! tile mem center using rows
  exact ⟨⟨v, hv, tile, mem, center⟩⟩

namespace Selection

variable (S : Selection R) {j r : ℕ}

def route := R.route S.v

theorem distinct (hj : j < k) : InjOn (S.tile j) (Finset.range (N + 1) : Set ℕ) := by
  intro r hr s hs eq
  have er := S.center j hj r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have es := S.center j hj s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  rw [eq] at er
  unfold height Window.center at er es
  have lt : (r : ℝ) < (s : ℝ) + 1 := by
    linarith only [(abs_le.mp er).1, (abs_le.mp es).2, R.small hj]
  have gt : (s : ℝ) < (r : ℝ) + 1 := by
    linarith only [(abs_le.mp es).1, (abs_le.mp er).2, R.small hj]
  have a : r < s + 1 := by exact_mod_cast lt
  have b : s < r + 1 := by exact_mod_cast gt
  omega

theorem bound (hj : j < k) :
    (∑ r ∈ Finset.range (N + 1),
      (|faceX (P.tile (S.tile j r)) (-1) - (j : ℝ)| + |slope (P.tile (S.tile j r))|)) ≤
        3 * D.B := by
  let f := fun i => |(P.tile i).center.1 - (j + 1 / 2 : ℝ)| + (P.tile i).inclination
  have sub : (Finset.range (N + 1)).image (S.tile j) ⊆ D.tiles j := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    exact S.mem j hj r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have le : (∑ r ∈ Finset.range (N + 1), f (S.tile j r)) ≤ D.B := by
    rw [← Finset.sum_image (S.distinct hj)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
      add_nonneg (abs_nonneg _) (P.tile i).inclination_nonneg)).trans (D.sum j hj)
  apply le_trans _ (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 3))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r hr =>
    D.position hj (S.mem j hj r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))

theorem faces (hj : j < k) (hr : r ≤ N) :
    let q := P.tile (S.tile j r)
    let F := S.route
    Facing q (-1) j (height F (j + 1) r) (4 * D.m) (F.ε j) ∧
    Facing q 1 (j + 1 : ℝ) (height F (j + 1) r + F.b (j + 1)) (4 * D.m) (F.ε (j + 1)) := by
  intro q F
  obtain ⟨p, t⟩ := D.face_heights hj (S.mem j hj r hr) (S.center j hj r hr)
  have eq : F.b (j + 1) = D.b j := pad_eq hj D.b
  have left := D.cost_left R.positive hj
  have right := D.cost_right R.positive hj
  rw [eq]
  exact ⟨⟨p.cos_pos, p.close, p.height.trans left, p.trim.trans left⟩,
    ⟨t.cos_pos, t.close, t.height.trans right, t.trim.trans right⟩⟩

theorem different {j' r' : ℕ} (hj : j < k) (hr : r ≤ N) (hj' : j' < k) (hr' : r' ≤ N)
    (ne : j ≠ j') : S.tile j r ≠ S.tile j' r' := by
  intro eq
  have one := (D.mem.mp (S.mem j hj r hr)).2
  rw [eq, (D.mem.mp (S.mem j' hj' r' hr')).2] at one
  exact ne one.symm

end Selection

end SquarePacking.Deficiency.ColumnPitch
