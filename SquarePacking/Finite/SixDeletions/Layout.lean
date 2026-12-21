module

public import SquarePacking.Finite.SixDeletions.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nonnegative decomposition of the corrected line array

Remove the two repeating strips from a refitted corner. The finite check
leaves a nonnegative 68 by 68 remainder. The interval strip begins at 60,
the grid-line strip at 61. The transpose uses the same data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Layout

abbrev Grid := ℕ → ℕ → ℕ

/-- Index measured from the nearer end of a list of length n. -/
def edge (n i : ℕ) := min i (n - 1 - i)

def size (P J : ℕ) (A : Grid) : ℕ :=
  ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range J, A p j

/-- All entries are integrated masses per tenth in billionths. The two
wall arrays are indexed by depth first and then by phase. -/
structure Data where
  remainder : Grid
  horizontal : Grid
  vertical : Grid
  loss : ℕ → ℕ

namespace Data

variable (D : Data)

def X (p j : ℕ) := if p < 68 ∧ j < 68 then D.remainder p j else 0
def H (p j : ℕ) := if p < 59 then D.horizontal p (j % 10) else 0
def V (j p : ℕ) := if j < 58 then D.vertical j (p % 10) else 0
def refundAt (j : ℕ) := if j < 60 then D.loss j else 0

/-- Horizontal segments on the actual board, including the corrections. -/
def board (a b p j : ℕ) : ℕ :=
  let y := edge (10 * b + 1) p
  let x := edge (10 * a) j
  D.X y x + (if 60 ≤ x then D.H y j else 0) + (if 61 ≤ y then D.V x p else 0)

/-- The part of the uncorrected side-15 corner visible below 7.55.
Only the line at 7 needs the six subtractions restored. -/
def corner (p j : ℕ) : ℕ :=
  D.X p j + (if 60 ≤ j then D.H p j else 0) + (if 61 ≤ p then D.V j p else 0) +
    (if p = 70 then D.refundAt j else 0)

/-- Three periods of the horizontal wall and its transverse lines. -/
def along (p j : ℕ) : ℕ := if 60 ≤ j ∧ j < 90 then D.H p j else 0
def across (p j : ℕ) : ℕ := if 60 ≤ p then D.V j p else 0

/-- Finite checks on the decoded arrays. Each sum uses one orientation. -/
structure Checked : Prop where
  interval : ∀ p < 59, ∀ i < 10, D.horizontal p (9 - i) = D.horizontal p i
  line : ∀ j < 58, ∀ i < 10, D.vertical j ((10 - i) % 10) = D.vertical j i
  loss : ∑ j ∈ Finset.range 60, D.loss j = reductions.sum
  start : size 141 140 (D.board 14 14) = 91987133530
  width : 2 * size 68 10 D.H = widthStep
  height : 2 * size 68 10 D.V + 2 * reductions.sum = heightStep

end Data

private theorem split_ends (n k : ℕ) (h : 2 * k ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range k, f i) + (∑ i ∈ Finset.range (n - 2 * k), f (k + i)) +
      ∑ i ∈ Finset.range k, f (n - 1 - i) := by
  calc
    _ = ∑ i ∈ Finset.range (k + (n - 2 * k) + k), f i := by
      congr 1
      exact congrArg Finset.range (by omega)
    _ = _ := by
      rw [Finset.sum_range_add, Finset.sum_range_add]
      congr 1
      rw [← Finset.sum_range_reflect (fun i => f (n - 1 - i)) k]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      congr 1
      omega

private theorem ends (n k : ℕ) (h : 2 * k ≤ n) (f : ℕ → ℕ) (zero : ∀ i, k ≤ i → f i = 0) :
    ∑ i ∈ Finset.range n, f (edge n i) = 2 * ∑ i ∈ Finset.range k, f i := by
  rw [split_ends n k h]
  have mid : ∑ i ∈ Finset.range (n - 2 * k), f (edge n (k + i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    apply zero
    unfold edge
    omega
  rw [mid, add_zero, two_mul]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    rw [Finset.mem_range] at hi <;> apply congrArg f <;> unfold edge <;> omega

private def strip (n k : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if k ≤ edge n i then f i else 0

private theorem strip_eq (n k : ℕ) (h : 2 * k ≤ n) (f : ℕ → ℕ) :
    strip n k f = ∑ i ∈ Finset.range (n - 2 * k), f (k + i) := by
  unfold strip
  rw [split_ends n k h]
  have z (g : ℕ → ℕ) (hg : ∀ i < k, edge n (g i) < k) :
      ∑ i ∈ Finset.range k, (if k ≤ edge n (g i) then f (g i) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (hg i (Finset.mem_range.mp hi)).not_ge
  rw [z (fun i => i) (by intro i hi; unfold edge; omega),
    z (fun i => n - 1 - i) (by intro i hi; unfold edge; omega), zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact ite_eq_left (by unfold edge; omega)

private theorem strip_step (n k : ℕ) (h : 2 * k ≤ n) (hk : (n - k) % 10 = 0)
    (f : ℕ → ℕ) (per : ∀ i j, i % 10 = j % 10 → f i = f j) :
    strip (n + 10) k f = strip n k f + ∑ i ∈ Finset.range 10, f i := by
  rw [strip_eq _ _ (by omega), strip_eq _ _ h, show n + 10 - 2 * k = n - 2 * k + 10 by omega,
    Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply per
  omega

private def wallCost (n k : ℕ) (A : Grid) :=
  2 * ∑ i ∈ Finset.range 68, strip n k (A i)

private theorem wall_step (n k : ℕ) (h : 2 * k ≤ n) (hk : (n - k) % 10 = 0)
    (A : Grid) (per : ∀ p i j, i % 10 = j % 10 → A p i = A p j) :
    wallCost (n + 10) k A = wallCost n k A + 2 * size 68 10 A := by
  simp only [wallCost, strip_step n k h hk _ (per _), Finset.sum_add_distrib, mul_add, size]

private theorem wall_eq {m n : ℕ} (hm : 136 ≤ m) (k : ℕ) (A : Grid)
    (z : ∀ p, 68 ≤ p → ∀ j, A p j = 0) :
    (∑ p ∈ Finset.range m, ∑ j ∈ Finset.range n,
      if k ≤ edge n j then A (edge m p) j else 0) = wallCost n k A := by
  apply ends m 68 hm (fun p => strip n k (A p))
  intro p hp
  simp [strip, z p hp]

namespace Data

variable (D : Data) {a b : ℕ}

def cost (a b : ℕ) := size (10 * b + 1) (10 * a) (D.board a b)

private theorem four_ends {m n : ℕ} (hm : 136 ≤ m) (hn : 136 ≤ n) :
    (∑ p ∈ Finset.range m, ∑ j ∈ Finset.range n, D.X (edge m p) (edge n j)) =
      4 * size 68 68 D.X := by
  have inner (p) := ends n 68 hn (D.X p) (by intro j hj; simp [X, hj.not_gt])
  have outer := ends m 68 hm (fun p => ∑ j ∈ Finset.range 68, D.X p j)
    (by intro p hp; simp [X, hp.not_gt])
  simp only [inner, ← Finset.mul_sum, outer, ← mul_assoc, size, show 2 * 2 = 4 by rfl]

private theorem cost_eq (ha : 14 ≤ a) (hb : 14 ≤ b) :
    D.cost a b = 4 * size 68 68 D.X + wallCost (10 * a) 60 D.H +
      wallCost (10 * b + 1) 61 D.V := by
  have u : 136 ≤ 10 * a := by omega
  have v : 136 ≤ 10 * b + 1 := by omega
  simp only [cost, size, board, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (D.four_ends v u) ?_) ?_
  · exact wall_eq v 60 D.H (by intro i hi j; simp [H, show ¬ i < 59 by omega])
  · rw [Finset.sum_comm]
    exact wall_eq u 61 D.V (by intro i hi j; simp [V, show ¬ i < 58 by omega])

theorem width_step (ha : 14 ≤ a) (hb : 14 ≤ b) :
    D.cost (a + 1) b = D.cost a b + 2 * size 68 10 D.H := by
  rw [D.cost_eq (by omega) hb, D.cost_eq ha hb, Nat.mul_succ,
    wall_step _ _ (by omega) (by omega) D.H (by intro p i j e; simp only [H, e])]
  rw [← add_assoc, add_right_comm]

theorem height_step (ha : 14 ≤ a) (hb : 14 ≤ b) :
    D.cost a (b + 1) = D.cost a b + 2 * size 68 10 D.V := by
  rw [D.cost_eq ha (by omega), D.cost_eq ha hb, show 10 * (b + 1) + 1 = 10 * b + 1 + 10 by omega,
    wall_step _ _ (by omega) (by omega) D.V (by intro p i j e; simp only [V, e]), ← add_assoc]

/-- Finite measurements give the corrected price at every aspect ratio. -/
theorem Checked.cost_eq {D : Data} (h : D.Checked) (L : LineTotals)
    (ha : 14 ≤ a) (hb : 14 ≤ b) :
    (D.cost a b : ℝ) = L.horizontal a b - 2 * reductions.sum * (b - 13 : ℝ) := by
  rw [L.affine ha hb]
  have hw : (2 * size 68 10 D.H : ℝ) = widthStep := by exact_mod_cast h.width
  have hv : (2 * size 68 10 D.V : ℝ) + 2 * reductions.sum = heightStep := by
    exact_mod_cast h.height
  induction a, ha using Nat.le_induction with
  | base =>
    induction b, hb using Nat.le_induction with
    | base =>
      have start : D.cost 14 14 = 91987133530 := h.start
      rw [start]
      norm_num [reference, widthStep, heightStep, refund]
    | succ b hb ih =>
      rw [D.height_step le_rfl hb]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ] at ih ⊢
      linarith
  | succ a ha ih =>
    rw [D.width_step ha hb]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ] at ih ⊢
    linarith

end Data

end Layout

end SquarePacking.Finite.SixDeletions
