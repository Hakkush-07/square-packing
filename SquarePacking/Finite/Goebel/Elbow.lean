module

public import SquarePacking.Finite.Goebel.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Staircase rows in a perturbed Göbel packing -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real Set

/-- Predecessors of a tile `s` in a horizontal row, counted from the pivot
towards the wall. The nominal pivot centre is `c`. Only the left wall is needed. -/
structure Leg (s : UnitSquare) (c : Point) (wall : ℝ) (n : ℕ) where
  tiles : Fin n → UnitSquare
  close : ∀ i, Near (tiles i).center (c.1 - ((i.val : ℝ) + 1), c.2) 0.04
  angle : ∀ i, |(tiles i).angle| ≤ π / 90
  apart : Pairwise fun i j => Disjoint (tiles i).openTile (tiles j).openTile
  last : ∀ i, Disjoint (tiles i).openTile s.openTile
  bounded : ∀ i, ∀ z ∈ (tiles i).openTile, wall ≤ z.1
  pivot : ∀ z ∈ s.openTile, wall ≤ z.1

theorem horizontal {s : UnitSquare} {Y : ℝ} (ha : |s.angle| ≤ π / 90)
    (hy : |Y - s.center.2| ≤ 0.33) :
    ∃ l r : ℝ, l = s.center.1 + (-(1/2) - (Y - s.center.2) * sin s.angle) / cos s.angle ∧
      r - l = 1 / cos s.angle ∧ 1 ≤ r - l ∧ s.center.1 < r ∧ r ≤ s.center.1 + 0.52 ∧
      ∀ x ∈ Ioo l r, (x, Y) ∈ s.openTile := by
  let a := sin s.angle
  let c := cos s.angle
  let t := Y - s.center.2
  have hs : |a| ≤ 0.035 := (tilt_bounds ha).1
  have hc : 0.999 ≤ c := (tilt_bounds ha).2.1
  have hc' : c ≤ 1 := cos_le_one _
  have hp : 0 < c := by linarith
  have hm : |t * a| ≤ 0.33 * 0.035 := by
    rw [abs_mul]
    exact mul_le_mul hy hs (abs_nonneg _) (by norm_num)
  let l := s.center.1 + (-(1/2) - t * a) / c
  let r := s.center.1 + (1/2 - t * a) / c
  have h : r - l = 1 / c := by
    unfold l r
    rw [add_sub_add_left_eq_sub, ← sub_div]
    ring
  refine ⟨l, r, rfl, h, ?_, ?_, ?_, ?_⟩
  · rw [h, le_div_iff₀ hp, one_mul]
    exact hc'
  · unfold r
    exact lt_add_of_pos_right _ (div_pos (by linarith [(abs_le.mp hm).2]) hp)
  · unfold r
    exact add_le_add le_rfl ((div_le_iff₀ hp).mpr (by linarith [(abs_le.mp hm).1]))
  · intro x hx
    have hm₁ := (div_lt_iff₀ hp).mp (lt_sub_iff_add_lt'.mpr hx.1 :
      (-(1/2) - t * a) / c < x - s.center.1)
    have hm₂ := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add'.mpr hx.2 :
      x - s.center.1 < (1/2 - t * a) / c)
    let u := (x - s.center.1) * c + t * a
    let v := -(x - s.center.1) * a + t * c
    have hu : |u| < 1/2 := by
      unfold u
      rw [abs_lt]
      constructor <;> linarith only [hm₁, hm₂]
    have huv : v * c = t - u * a := by
      unfold u v c a
      linear_combination t * sin_sq_add_cos_sq s.angle
    have hv : |v| < 1/2 := by
      apply (mul_lt_mul_iff_left₀ hp).mp
      rw [← abs_of_pos hp, ← abs_mul, huv]
      have hu' : |u * a| ≤ 1/2 * 0.035 := by
        rw [abs_mul]
        exact mul_le_mul hu.le hs (abs_nonneg _) (by norm_num)
      change |t| ≤ 0.33 at hy
      linarith only [abs_sub t (u * a), hy, hu', hc, le_abs_self c]
    exact ⟨abs_lt.mp hu, abs_lt.mp hv⟩

/-- The chord farther towards the wall yields a bound with a positive term
linear in the absolute sine of the pivot's tilt. This includes an empty leg. -/
theorem Leg.bound {s : UnitSquare} {c : Point} {w : ℝ} {n : ℕ} (H : Leg s c w n)
    (ha : |s.angle| ≤ π / 90) (hc : Near s.center c 0.04) :
    w + n + (1 - cos s.angle / 2) + |sin s.angle| / 4 ≤ s.center.1 := by
  obtain ⟨t, ht, hs⟩ : ∃ t : ℝ, |t| ≤ 1/4 ∧ t * sin s.angle = |sin s.angle| / 4 := by
    rcases le_total 0 (sin s.angle) with h | h
    · exact ⟨1/4, by norm_num, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-(1/4), by norm_num, by rw [abs_of_nonpos h]; ring⟩
  let Y := s.center.2 + t
  have hu := hc.coords (by norm_num)
  have rows (i : Fin n) : |Y - (H.tiles i).center.2| ≤ 0.33 ∧
      (H.tiles i).center.1 ≤ s.center.1 - 0.92 := by
    have h := (H.close i).coords (by norm_num)
    simp only at h
    unfold Y
    rw [abs_le]
    obtain ⟨h₁, h₂⟩ := abs_le.mp h.2
    obtain ⟨h₃, h₄⟩ := abs_le.mp hu.2
    obtain ⟨h₅, h₆⟩ := abs_le.mp ht
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    linarith only [(abs_le.mp h.1).2, (abs_le.mp hu.1).1, Nat.cast_nonneg (α := ℝ) i.val]
  obtain ⟨L, R, hL, -, width, right, -, inside⟩ := horizontal (Y := Y) ha (by
    unfold Y
    rw [add_sub_cancel_left]
    linarith)
  have left : w ≤ L := by
    by_contra! h
    obtain ⟨x, h₁, h₂⟩ := exists_between (lt_min h (by linarith only [width] : L < R))
    exact (lt_min_iff.mp h₂).1.not_ge (H.pivot _ (inside x ⟨h₁, (lt_min_iff.mp h₂).2⟩))
  choose l r _hw _sec len _hr limit mem using fun i => horizontal (H.angle i) (rows i).1
  have sub (i : Fin n) : Ioo (l i) (r i) ⊆ Icc w L := by
    intro x hx
    refine ⟨H.bounded i _ (mem i x hx), ?_⟩
    by_contra! h
    exact Set.disjoint_left.mp (H.last i) (mem i x hx)
      (inside x ⟨h, by linarith only [hx.2, limit i, (rows i).2, right]⟩)
  have dis : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)) :=
    fun i j hij => Set.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (H.apart hij) (mem i x hi) (mem j x hj)
  have count := count_chords left len sub dis
  unfold Y at hL
  rw [add_sub_cancel_left, hs] at hL
  have hp : 0 < cos s.angle := by linarith [(tilt_bounds ha).2.1]
  have h : 1 - cos s.angle / 2 + |sin s.angle| / 4 ≤
      -((-(1 / 2) - |sin s.angle| / 4) / cos s.angle) := by
    rw [← neg_div, le_div_iff₀ hp]
    linarith only [sq_nonneg (1 - cos s.angle),
      mul_nonneg (sub_nonneg.mpr (cos_le_one s.angle)) (abs_nonneg (sin s.angle))]
  linarith only [h, hL, count]

/-- Interchange the axes to read a column as a row. -/
def swapAxes (s : UnitSquare) : UnitSquare := ⟨s.center.swap, -s.angle⟩

/-- The nominal centre of an axis-parallel tile with upper right vertex `p₀`. -/
def centre (p₀ : Point) : Point := (p₀.1 - 1/2, p₀.2 - 1/2)

/-- Two staircase legs, sharing the tile at their elbow. The indices count
predecessors only, so the number of selected tiles here is `i + j + 1`. -/
structure Elbow (i j : ℕ) (wall p₀ : Point) where
  tile : UnitSquare
  angle : |tile.angle| ≤ π / 90
  close : Near tile.center (centre p₀) 0.04
  row : Leg tile (centre p₀) wall.1 i
  column : Leg (swapAxes tile) (centre p₀).swap wall.2 j

namespace Elbow

variable {i j : ℕ} {wall p₀ : Point} (E : Elbow i j wall p₀)

/-- Actual inward vertex of the pivot tile. -/
def vertex : Point := E.tile.verticalLine (1 / 2) (1 / 2)

/-- The inward vertex stays out of every other open tile in the packing. -/
theorem outside {s : UnitSquare} (h : Disjoint E.tile.openTile s.openTile) :
    E.vertex ∉ s.openTile := by
  have h' : Disjoint E.tile.closedTile s.openTile := by
    simpa only [UnitSquare.closure_openTile] using h.closure_left s.isOpen_openTile
  apply Set.disjoint_left.mp h'
  unfold UnitSquare.closedTile vertex
  rw [mem_preimage, UnitSquare.coord_verticalLine]
  norm_num [mem_prod]

theorem near_vertex : Near E.vertex p₀ 0.065 := by
  let m : Point := (E.tile.center.1 + 1 / 2, E.tile.center.2 + 1 / 2)
  have hm : Near m p₀ 0.04 := by
    have h := E.close
    simp only [Near, m, centre] at *
    linarith only [h]
  have hu : Near E.vertex m 0.025 := by
    simp only [Near, m, vertex, UnitSquare.verticalLine]
    linarith only [sin_sq_add_cos_sq E.tile.angle, (tilt_bounds E.angle).2.2]
  convert hu.trans hm (by norm_num) (by norm_num) using 1
  norm_num

/-- The two inward displacements measured relative to the new walls. -/
def dx : ℝ := E.vertex.1 - wall.1 - (i + 1 : ℝ)
def dy : ℝ := E.vertex.2 - wall.2 - (j + 1 : ℝ)

/-- Staircase displacement lies in a cone about the positive diagonal. -/
theorem cone :
    |sin E.tile.angle| / 2 ≤ E.dx + E.dy ∧ |E.dx - E.dy| ≤ 2 * (E.dx + E.dy) := by
  have hx := E.row.bound E.angle E.close
  have hswap : Near (swapAxes E.tile).center (centre p₀).swap 0.04 := by
    simp only [Near, swapAxes, Prod.fst_swap, Prod.snd_swap, add_comm]
    simpa only [Near, add_comm] using E.close
  have hy := E.column.bound (by simpa [swapAxes] using E.angle) hswap
  simp only [swapAxes, sin_neg, cos_neg, abs_neg, Prod.fst_swap] at hy
  simp only [dx, dy, vertex, UnitSquare.verticalLine]
  rw [abs_le]
  have ha := abs_nonneg (sin E.tile.angle)
  have hb := le_abs_self (sin E.tile.angle)
  have hc := neg_le_abs (sin E.tile.angle)
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hx, hy]

/-- Equality of the diagonal projection fixes both coordinates relative to
the walls, and the tilt must vanish. -/
theorem pinned (h : E.dx + E.dy = 0) :
    E.dx = 0 ∧ E.dy = 0 ∧ E.tile.angle = 0 := by
  obtain ⟨u, v⟩ := E.cone
  obtain ⟨a, b⟩ := abs_le.mp v
  refine ⟨by linarith, by linarith, ?_⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp E.angle
  apply (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

end Elbow

end SquarePacking.Goebel
