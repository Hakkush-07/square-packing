module

public import SquarePacking.Deficiency.StripCover.Block
public import SquarePacking.Deficiency.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from tile errors to column errors

A unit column of centers needs only a width-three box for the tiles.
This gives a uniform count without constructing a row enumeration.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

variable {n k a h : ℕ} {P : Packing (Fin n) k k} {c : ℕ → Ordered.Arc}

/-- Column j occupies the cell [j,j+1] and contributes arc j+1. -/
structure Columns (P : Packing (Fin n) k k) (c : ℕ → Ordered.Arc) (a h : ℕ)
    (col : Fin n → ℕ) (τ e : ℕ → ℝ) : Prop where
  index : ∀ i ∈ stripTiles P a h, col i < k
  center : ∀ i ∈ stripTiles P a h,
    (P.tile i).center.1 ∈ Icc (col i : ℝ) (col i + 1)
  small : ∀ j < k, τ j ≤ 1 / 16
  nonneg : ∀ j < k, 0 ≤ e j
  cap : ∀ i ∈ stripTiles P a h, (P.tile i).inclination ≤ τ (col i)
  fit : ∀ i ∈ stripTiles P a h,
    (P.tile i).inclination ≤ |(c (col i + 1)).tilt| + e (col i)

variable {col : Fin n → ℕ} {τ e : ℕ → ℝ} (D : Columns P c a h col τ e)

include D

theorem Columns.count (j : ℕ) :
    (((stripTiles P a h).filter fun i => col i = j).card : ℝ) ≤ 3 * (h + 4) := by
  let s := (stripTiles P a h).filter fun i => col i = j
  let B := Icc ((j : ℝ) - 1) (j + 2) ×ˢ padded a h
  have fin : volume B ≠ ∞ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have sub : (⋃ i ∈ s, (P.tile i).openTile) ⊆ B := by
    refine iUnion₂_subset fun i hi p hp => ?_
    obtain ⟨mem, he⟩ := Finset.mem_filter.mp hi
    have loc := D.center i mem
    rw [he] at loc
    obtain ⟨l, r⟩ := loc
    obtain ⟨u, v⟩ := abs_lt.mp (center_bounds hp).1
    exact ⟨⟨by linarith, by linarith⟩, stripTiles_cover mem hp⟩
  have hd : (s : Set (Fin n)).PairwiseDisjoint (fun i => (P.tile i).openTile) :=
    fun _ _ _ _ hij => P.disjoint hij
  have bound := measureReal_mono sub fin
  rw [measureReal_biUnion_finset hd (fun i _ => (P.tile i).isOpen_openTile.measurableSet)
    (fun i _ => by simp)] at bound
  have area : volume.real B = 3 * (h + 4) := by
    unfold B
    rw [padded, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) h])]
    ring
  rw [area] at bound
  simpa [measureReal_def, s] using bound

theorem Columns.error :
    (∑ i ∈ stripTiles P a h, (P.tile i).inclination ^ 2) +
      2 * (∑ i ∈ stripTiles P a h, e (col i)) ≤
        3 * (h + 4) * ∑ j ∈ Finset.Ico 0 k, (τ j ^ 2 + 2 * e j) := by
  have maps : MapsTo col (stripTiles P a h : Set (Fin n)) (Finset.Ico 0 k : Set ℕ) :=
    fun i hi => Finset.mem_Ico.mpr ⟨Nat.zero_le _, D.index i hi⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to maps,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let s := (stripTiles P a h).filter fun i => col i = j
  apply le_trans (b := ∑ _i ∈ s, (τ j ^ 2 + 2 * e j))
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨mem, he⟩ := Finset.mem_filter.mp hi
    have b := D.cap i mem
    rw [he] at b ⊢
    exact add_le_add (pow_le_pow_left₀ (P.tile i).inclination_nonneg b _) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (D.count j) (add_nonneg (sq_nonneg _)
    (mul_nonneg zero_le_two (D.nonneg j (Finset.mem_Ico.mp hj).2)))

end SquarePacking.Deficiency.StripCover
