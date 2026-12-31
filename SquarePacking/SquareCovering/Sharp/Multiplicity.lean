module

public import SquarePacking.SquareCovering.Lower.Plane
import Mathlib.Tactic.Linarith

/-! # Replacing tiles of an optimal cover inside a disk -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

variable {n : ℕ} {L : ℝ} {t : Fin n → UnitSquare}

/-- If the tiles left in place together with a new family still cover the
board, the new family must be at least as large as the one removed. -/
theorem replacement (opt : n = number ⊤ L) (s : Finset (Fin n))
    {ι : Type*} [Fintype ι] (u : ι → UnitSquare)
    (cover : ∀ p ∈ rect L L, (∃ i ∉ s, p ∈ (t i).closedTile) ∨
      ∃ j, p ∈ (u j).closedTile) :
    s.card ≤ Fintype.card ι := by
  let a : ↥(sᶜ) ⊕ ι → UnitSquare := Sum.elim (fun i => t i.val) u
  have ca : Covers a (rect L L) := by
    intro p hp
    rcases cover p hp with ⟨i, hi, mem⟩ | ⟨j, mem⟩
    · exact ⟨.inl ⟨i, Finset.mem_compl.mpr hi⟩, mem⟩
    · exact ⟨.inr j, mem⟩
  have b := (CanCover.of_fintype ca (usesAtMost_top _)).number_le
  rw [← opt, Fintype.card_sum, Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at b
  have le : s.card ≤ n := by simpa using s.card_le_univ
  omega

/-- In fact every tile has a private point on the board. -/
theorem essential (c : Covers t (rect L L)) (opt : n = number ⊤ L) (i : Fin n) :
    ∃ p ∈ rect L L, p ∈ (t i).closedTile ∧ ∀ j, p ∈ (t j).closedTile → j = i := by
  by_contra! h
  have no := replacement (t := t) opt {i} (fun j : Fin 0 => Fin.elim0 j) (by
    intro p hp
    obtain ⟨j, hj⟩ := c p hp
    left
    by_cases e : j = i
    · subst j
      obtain ⟨k, hk, ne⟩ := h p hp hj
      exact ⟨k, by simpa, hk⟩
    · exact ⟨j, by simpa, hj⟩)
  simp at no

theorem disk_coord {p x : Point} {r : ℝ} (hx : x ∈ disk p r) :
    |x.1 - p.1| < r ∧ |x.2 - p.2| < r := by
  change dist (Complex.measurableEquivRealProd.symm x)
    (Complex.measurableEquivRealProd.symm p) < r at hx
  rw [dist_eq_norm] at hx
  exact ⟨(Complex.abs_re_le_norm _).trans_lt hx, (Complex.abs_im_le_norm _).trans_lt hx⟩

/-- Count indices, even if the disk meets only a corner of a tile. -/
theorem original_count (c : Covers t (rect L L)) (opt : n = number ⊤ L)
    (p : Point) {r : ℝ} (hr : 0 ≤ r) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, (t i).center ∈ disk p (r + 1)) :
    s.card ≤ (2 * ⌈r + 2⌉₊) ^ 2 := by
  let k := ⌈r + 2⌉₊
  have ge : r + 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 0 < 2 * k := by
    have pk : 0 < (k : ℝ) := by linarith
    exact mul_pos (by decide) (Nat.cast_pos.mp pk)
  let z : Point := (p.1 - k, p.2 - k)
  let u (j : Fin (2 * k) × Fin (2 * k)) := (grid _ _ j).translate z
  suffices s.card ≤ Fintype.card (Fin (2 * k) × Fin (2 * k)) by simpa [sq, k] using this
  apply replacement (t := t) opt s u
  intro x hx
  obtain ⟨i, hi⟩ := c x hx
  by_cases mem : i ∈ s
  · right
    have box : x - z ∈ rect (↑(2 * k)) (↑(2 * k)) := by
      have a := disk_coord (hs i mem)
      have b := disk_coord ((t i).closedTile_subset_disk hi)
      simp only [rect, z, mem_prod, Prod.fst_sub, Prod.snd_sub, mem_Icc,
        Nat.cast_mul, Nat.cast_ofNat]
      constructor
      · constructor <;> linarith only [abs_lt.mp a.1, abs_lt.mp b.1, ge]
      · constructor <;> linarith only [abs_lt.mp a.2, abs_lt.mp b.2, ge]
    obtain ⟨j, hj⟩ := grid_covers hk hk _ box
    exact ⟨j, (UnitSquare.mem_closedTile_translate _ _ _).mpr hj⟩
  · exact Or.inl ⟨i, mem, hi⟩

end SquarePacking.SquareCovering.Sharp
