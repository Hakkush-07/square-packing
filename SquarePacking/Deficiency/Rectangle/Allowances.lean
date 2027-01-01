module

public import SquarePacking.Deficiency.Rectangle.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Face allowances and the summable part of the error

The total allowance controls displacement. Only an individual allowance
has to fit the snapping threshold. For either incident column its excess
over twice the local charge is bounded by 60 s times that column's peak. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

variable {m n : ℕ} {Q : Packing (Fin m) n n} {D : Band Q} {K H s T Z ζ : ℝ}

def face (D : Band Q) (K ζ : ℝ) (i : ℕ) :=
  ζ + pad n (charge D K) i + pad n (charge D K) (i + 1)

def residual (D : Band Q) (K ζ : ℝ) (j : ℕ) :=
  2 * (face D K ζ j + face D K ζ (j + 1))

namespace Control

variable (c : Control D K H s T Z)
include c

theorem nonneg : 0 ≤ s := by linarith only [c.margin, D.nm]

theorem small : 30 * s ≤ 1 := by linarith only [c.margin, D.small]

theorem fee : D.costBound ≤ 5 * Z + 33 * s * T := by
  rw [Band.costBound, c.size, c.margin]
  linarith only [c.holes, c.scale, c.energy, c.variation,
    mul_le_mul_of_nonneg_left c.total c.nonneg]

omit c in
theorem load_le {j : ℕ} (hj : j < n) :
    K * load Q D.l D.u j ≤ charge D K j := by
  unfold charge Band.tiltError
  linarith only [D.shortfall_nn j, D.nd j hj, sq_nonneg (D.τ j)]

theorem charge_nn {j : ℕ} (hj : j < n) : 0 ≤ charge D K j :=
  (mul_nonneg c.positive.le (load_nn ..)).trans (load_le hj)

theorem cost {j : ℕ} (_hj : j < n) : D.cost j ≤ charge D K j + 30 * s * D.τ j := by
  unfold Band.cost Band.pitchError drift charge Band.tiltError
  rw [c.margin]
  linarith only [sq_nonneg (D.τ j), mul_nonneg c.positive.le (load_nn Q D.l D.u j)]

theorem allowance (ζ : ℝ) (i : ℕ) : D.allowance ζ i ≤ ζ + 2 * (Z + 90 * s ^ 2) := by
  have b (r) : pad n D.cost r ≤ Z + 90 * s ^ 2 := by
    rw [pad]
    split
    · rename_i hr
      have lt : r - 1 < n := by omega
      have z := (Finset.single_le_sum (f := charge D K)
        (fun _ h => c.charge_nn (Finset.mem_range.mp h)) (Finset.mem_range.mpr lt)).trans c.budget
      have t := (D.cap _ lt).trans_eq c.margin
      linarith only [c.cost lt, z, mul_le_mul_of_nonneg_left t c.nonneg]
    exact add_nonneg (c.nonneg.trans c.scale) (by positivity)
  unfold Band.allowance
  linarith only [b i, b (i + 1)]

theorem pad_nonneg (i : ℕ) : 0 ≤ pad n (charge D K) i := by
  rw [pad]
  split
  · rename_i hi
    exact c.charge_nn (by omega)
  exact le_rfl

theorem face_nn (pz : 0 < ζ) (i : ℕ) : 0 ≤ face D K ζ i :=
  add_nonneg (add_nonneg pz.le (c.pad_nonneg i)) (c.pad_nonneg (i + 1))

theorem residual_nn (pz : 0 < ζ) (j : ℕ) : 0 ≤ residual D K ζ j :=
  mul_nonneg zero_le_two (add_nonneg (c.face_nn pz j) (c.face_nn pz (j + 1)))

theorem residual_sum (pz : 0 < ζ) :
    (∑ j ∈ Finset.range n, residual D K ζ j) ≤ 4 * (((n : ℝ) + 1) * ζ + 2 * Z) := by
  let b := charge D K
  have l : (∑ i ∈ Finset.range (n + 1), pad n b i) = ∑ j ∈ Finset.range n, b j := by
    rw [Finset.sum_range_succ', pad_left, add_zero]
    exact Finset.sum_congr rfl fun _ hi => pad_eq (Finset.mem_range.mp hi) b
  have r : (∑ i ∈ Finset.range (n + 1), pad n b (i + 1)) = ∑ j ∈ Finset.range n, b j := by
    rw [Finset.sum_range_succ, pad_right, add_zero]
    exact Finset.sum_congr rfl fun _ hi => pad_eq (Finset.mem_range.mp hi) b
  have tot : (∑ i ∈ Finset.range (n + 1), face D K ζ i) ≤ ((n : ℝ) + 1) * ζ + 2 * Z := by
    unfold face
    dsimp only [b] at l r
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, l, r, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith only [c.budget]
  have a := tot
  rw [Finset.sum_range_succ] at a
  rw [Finset.sum_range_succ'] at tot
  unfold residual
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [a, tot, c.face_nn pz n, c.face_nn pz 0]

theorem incident (pz : 0 < ζ) {j : ℕ} (hj : j < n) (hit : (D.tiles j).Nonempty)
    {i : ℕ} (hi : i = j ∨ i = j + 1) :
    D.allowance ζ i ≤ residual D K ζ j + 60 * s * D.τ j := by
  have nt := (D.column hj).nn
  have add : 0 ≤ 30 * s * D.τ j := mul_nonneg (mul_nonneg (by norm_num) c.nonneg) nt
  have other (r : ℕ) (left : j ≤ r) (right : r ≤ j + 2) :
      pad n D.cost r ≤ pad n (charge D K) r + charge D K j + 30 * s * D.τ j := by
    unfold pad
    split
    · rename_i hr
      have lt : r - 1 < n := by omega
      have cmp := (c.adjacent j hj hit _ lt (by omega) (by omega)).trans
        (add_le_add le_rfl (load_le hj))
      linarith only [c.cost lt, mul_le_mul_of_nonneg_left cmp c.nonneg,
        mul_le_mul_of_nonneg_right c.small (c.charge_nn hj)]
    exact add_nonneg (add_nonneg le_rfl (c.charge_nn hj)) add
  unfold residual
  rcases hi with rfl | rfl
  · have f := c.face_nn pz (i + 1)
    rw [face, pad_eq hj] at f
    unfold Band.allowance face
    rw [pad_eq hj, pad_eq hj]
    linarith only [c.cost hj, other i le_rfl (by omega), pz, c.pad_nonneg i, f]
  have f := c.face_nn pz j
  rw [face, pad_eq hj] at f
  unfold Band.allowance face
  rw [pad_eq hj, pad_eq hj]
  linarith only [c.cost hj, other (j + 2) (by omega) le_rfl, pz, c.pad_nonneg (j + 2), f]

end Control
end Columns

end SquarePacking.Deficiency.Rectangle
