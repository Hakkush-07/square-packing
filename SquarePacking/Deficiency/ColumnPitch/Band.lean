module

public import SquarePacking.Deficiency.ColumnPitch.Phase
public import SquarePacking.Deficiency.StripCover.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recognizing the tiles of a fixed column

The input is horizontal alignment and local bounds on inclination.
There is no vertical grid assumption and no enumeration of the tiles. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k : ℕ} {P : Packing (Fin n) k k}

def group (P : Packing (Fin n) k k) (l u : ℝ) (col : Fin n → ℕ) (j : ℕ) :=
  Finset.univ.filter fun i => (P.tile i).center.2 ∈ Icc (l - 1) (u + 1) ∧ col i = j

/-- The sums in (O9) and the local tilt bounds in (O10) on a fixed
band. Columns in the physical board are numbered from zero. -/
structure Band (P : Packing (Fin n) k k) where
  l : ℝ
  u : ℝ
  bottom : 0 ≤ l
  top : u ≤ k
  col : Fin n → ℕ
  index : ∀ i, (P.tile i).center.2 ∈ Icc (l - 1) (u + 1) → col i < k
  m : ℝ
  nm : 0 ≤ m
  small : m ≤ 1 / 16
  B : ℝ
  nB : 0 ≤ B
  τ : ℕ → ℝ
  b : ℕ → ℝ
  d : ℕ → ℝ
  cap : ∀ j < k, τ j ≤ m
  nb : ∀ j < k, |b j| ≤ 2 * τ j
  nd : ∀ j < k, 0 ≤ d j
  center : ∀ j < k, ∀ i ∈ group P l u col j, |(P.tile i).center.1 - (j + 1 / 2 : ℝ)| ≤ m
  angle : ∀ j < k, ∀ i ∈ group P l u col j, (P.tile i).inclination ≤ τ j
  near : ∀ j < k, ∀ i ∈ group P l u col j, |slope (P.tile i) - b j| ≤ d j
  sum : ∀ j < k, (∑ i ∈ group P l u col j,
    (|(P.tile i).center.1 - (j + 1 / 2 : ℝ)| + (P.tile i).inclination)) ≤ B

namespace Band

variable (D : Band P) {j : ℕ}

def tiles (j : ℕ) := group P D.l D.u D.col j

theorem mem {i : Fin n} :
    i ∈ D.tiles j ↔ (P.tile i).center.2 ∈ Icc (D.l - 1) (D.u + 1) ∧ D.col i = j := by
  simp [tiles, group]

private theorem find {i : Fin n} {x y : ℝ} (hx : x ∈ middle (j + 1 / 2 : ℝ))
    (hy : y ∈ Icc D.l D.u) (hit : (x, y) ∈ (P.tile i).openTile) :
    i ∈ D.tiles j := by
  obtain ⟨lo, up⟩ := hy
  obtain ⟨a, b⟩ := abs_lt.mp (center_bounds hit).2
  have band : (P.tile i).center.2 ∈ Icc (D.l - 1) (D.u + 1) := ⟨by linarith, by linarith⟩
  have it : i ∈ D.tiles (D.col i) := D.mem.mpr ⟨band, rfl⟩
  have idx := D.index _ band
  have z := D.center _ idx i it
  have t := ((D.angle _ idx i it).trans (D.cap _ idx)).trans D.small
  have left := abs_le.mp (center_range hx)
  have right := abs_le.mp (tile_overhang hit)
  change -(1 / 2 + (P.tile i).inclination / 2) ≤ x - (P.tile i).center.1 ∧
    x - (P.tile i).center.1 ≤ 1 / 2 + (P.tile i).inclination / 2 at right
  have small := D.small
  obtain ⟨c, d⟩ := abs_le.mp z
  refine D.mem.mpr ⟨band, ?_⟩
  rcases lt_trichotomy (D.col i) j with h | h | h
  · have : (D.col i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · exact h
  have : (j : ℝ) + 1 ≤ D.col i := by exact_mod_cast h
  linarith

theorem column (hj : j < k) :
    Column P (D.tiles j) (j + 1 / 2) D.l D.u D.m (D.τ j) (D.b j) (D.d j) where
  inside := by
    rintro ⟨x, y⟩ ⟨⟨bot, top⟩, low, high⟩
    have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    refine ⟨?_, D.bottom.trans low, high.trans D.top⟩
    change 0 ≤ x ∧ x ≤ (k : ℝ)
    simp only at bot top
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  hit := fun _ _ _ => D.find
  small := D.small
  cap := D.cap j hj
  nb := D.nb j hj
  nd := D.nd j hj
  center := D.center j hj
  angle := D.angle j hj
  near := D.near j hj

end Band

end SquarePacking.Deficiency.ColumnPitch
