module

public import SquarePacking.Geometry.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import SquarePacking.Geometry.ContactChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smaller square with the prescribed fronts and core

The upright groups consist of a staircase of length a and the a−1
non-end cells of the next diagonal. The core is a full diamond grid.
The indexing keeps the prescribed positions visible in the packing.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Ring

open Real Set

def ρ : ℝ := √2 / 2

theorem rho_bounds : 707 / 1000 < ρ ∧ ρ < 708 / 1000 := by
  unfold ρ
  constructor <;> nlinarith [sqrt_nonneg 2, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem rho_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ
  linarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

def board (a b : ℕ) : ℝ := max (2 * a) (a + 2 + (b - 2 : ℝ) * ρ)

abbrev Corner (a : ℕ) := (Σ i : Fin a, Fin (i.val + 1)) ⊕ Fin (a - 1)
abbrev Index (a b : ℕ) :=
  (Bool × Bool × Corner a) ⊕ (Fin (b - 2) × Fin (b - 2))

/-- Zero-based distances in grid cells from the two incident walls. -/
def address {a : ℕ} : Corner a → ℕ × ℕ
  | .inl ⟨i, j⟩ => (a - 1 - i.val, j.val)
  | .inr i => (i.val + 1, a - (i.val + 1))

private theorem valid {a : ℕ} (p : Corner a) :
    (address p).1 < a ∧ (address p).2 < a ∧ (address p).1 + (address p).2 ≤ a := by
  rcases p with ⟨i,j⟩ | i <;> simp only [address] <;> omega

private theorem unique {a : ℕ} : Function.Injective (@address a) := by
  rintro (⟨i,j⟩ | i) (⟨k,l⟩ | k) he
  all_goals simp only [address, Prod.mk.injEq] at he
  · have eq : i = k := Fin.ext (by omega)
    subst k
    have : j = l := Fin.ext (by omega)
    subst l
    rfl
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- Every prescribed front cell, whose zero-based indices sum to a−2, occurs. -/
theorem front {a i j : ℕ} (eq : i + j + 2 = a) : ∃ p : Corner a, address p = (i,j) := by
  refine ⟨.inl ⟨⟨j + 1, by omega⟩, ⟨j, by simp⟩⟩, ?_⟩
  change (a - 1 - (j + 1), j) = (i, j)
  exact Prod.ext (show a - 1 - (j + 1) = i by omega) rfl

def wall (L : ℝ) (r : Bool) (x : ℝ) : ℝ := if r then L - x else x

def level {k : ℕ} (i : Fin k) : ℝ := i.val + 1 / 2 - k / 2

def placement {a b : ℕ} (L : ℝ) : Index a b → UnitSquare
  | .inl (r, s, p) =>
    ⟨(wall L r ((address p).1 + 1 / 2 : ℝ), wall L s ((address p).2 + 1 / 2 : ℝ)), 0⟩
  | .inr (i, j) =>
    ⟨(L / 2 + ρ * (level i + level j), L / 2 + ρ * (level i - level j)), π / 4⟩

private theorem cell {a b : ℕ} {L : ℝ} {r s : Bool} {p : Corner a} {z : Point}
    (hz : z ∈ (placement (a := a) (b := b) L (.inl (r, s, p))).openTile) :
    wall L r z.1 ∈ Ioo ((address p).1 : ℝ) ((address p).1 + 1) ∧
    wall L s z.2 ∈ Ioo ((address p).2 : ℝ) ((address p).2 + 1) := by
  simp only [UnitSquare.openTile, mem_preimage, mem_prod, mem_Ioo, UnitSquare.coord, placement,
    Real.cos_zero, Real.sin_zero] at hz ⊢
  cases r <;> cases s <;> simp [wall] at hz ⊢ <;> constructor <;> constructor <;> linarith

private theorem diamond {a b : ℕ} {L : ℝ} {i j : Fin (b - 2)} {z : Point}
    (hz : z ∈ (placement (a := a) (b := b) L (.inr (i, j))).openTile) :
    (z.1 + z.2 - L) * ρ ∈ Ioo (level i - 1 / 2) (level i + 1 / 2) ∧
    (z.1 - z.2) * ρ ∈ Ioo (level j - 1 / 2) (level j + 1 / 2) := by
  simp only [UnitSquare.openTile, mem_preimage, mem_prod, mem_Ioo, UnitSquare.coord, placement,
    Real.cos_pi_div_four, Real.sin_pi_div_four, show √2 / 2 = ρ from rfl] at hz ⊢
  have hi := congrArg (fun x : ℝ => x * level i) rho_sq
  have hj := congrArg (fun x : ℝ => x * level j) rho_sq
  constructor <;> constructor <;> linarith

private theorem inner {a b : ℕ} {L : ℝ} {i j : Fin (b - 2)} {z : Point}
    (hz : z ∈ (placement (a := a) (b := b) L (.inr (i, j))).openTile) :
    ∀ r s : Bool, L - (b - 2 : ℝ) * ρ < wall L r z.1 + wall L s z.2 := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := diamond hz
  have pos : 0 < ρ := by linarith [rho_bounds.1]
  have hb : 2 ≤ b := by have := i.isLt; omega
  have hi : (i.val : ℝ) + 1 ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  unfold level at *
  simp only [Nat.cast_sub hb, Nat.cast_ofNat] at *
  have eq := congrArg (fun v : ℝ => ((b : ℝ) - 2) * v) rho_sq
  rintro (_ | _) (_ | _) <;> simp only [wall, Bool.false_eq_true,
    ↓reduceIte] <;> apply lt_of_mul_lt_mul_right _ pos.le <;>
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]

private theorem intervals {i j : ℕ} {x : ℝ} (p : x ∈ Ioo (i : ℝ) (i + 1))
    (q : x ∈ Ioo (j : ℝ) (j + 1)) : i = j := by
  have h : i < j + 1 := by exact_mod_cast p.1.trans q.2
  have k : j < i + 1 := by exact_mod_cast q.1.trans p.2
  omega

private theorem axis {a i j : ℕ} {L x : ℝ} {r s : Bool}
    (hi : i < a) (hj : j < a) (wide : 2 * (a : ℝ) ≤ L)
    (p : wall L r x ∈ Ioo (i : ℝ) (i + 1)) (q : wall L s x ∈ Ioo (j : ℝ) (j + 1)) :
    r = s ∧ i = j := by
  have h : (i : ℝ) + 1 ≤ a := by exact_mod_cast hi
  have k : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj
  have eq : r = s := by
    cases r <;> cases s <;> first | rfl | (simp [wall] at p q; linarith)
  subst s
  exact ⟨rfl, intervals p q⟩

private theorem on_board {a i : ℕ} {L x : ℝ} {r : Bool} (hi : i < a)
    (wide : 2 * (a : ℝ) ≤ L) (p : wall L r x ∈ Ioo (i : ℝ) (i + 1)) : x ∈ Icc 0 L := by
  have : (i : ℝ) + 1 ≤ a := by exact_mod_cast hi
  cases r <;> simp [wall] at p <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem separate {a b : ℕ} {L : ℝ} {r s : Bool} {p : Corner a}
    {i j : Fin (b - 2)} {z : Point} (room : (a : ℝ) + 2 + (b - 2 : ℝ) * ρ ≤ L)
    (hz : z ∈ (placement (a := a) (b := b) L (.inl (r, s, p))).openTile)
    (ht : z ∈ (placement (a := a) (b := b) L (.inr (i, j))).openTile) : False := by
  have h : ((address p).1 : ℝ) + (address p).2 ≤ a := by exact_mod_cast (valid p).2.2
  linarith [(cell hz).1.2, (cell hz).2.2, inner ht r s]

private theorem same_level {k : ℕ} {i j : Fin k} {x : ℝ}
    (p : x ∈ Ioo (level i - 1 / 2) (level i + 1 / 2))
    (q : x ∈ Ioo (level j - 1 / 2) (level j + 1 / 2)) : i = j := by
  apply Fin.ext
  unfold level at *
  apply intervals (x := x + k / 2)
  all_goals constructor <;> linarith [p.1, p.2, q.1, q.2]

/-- A packing of the indicated placements, including the full tilted core. -/
theorem construction {a b : ℕ} (hbal : |(a : ℝ) - b * ρ| < 1) :
    ∃ P : Packing (Index a b) (board a b) (board a b), P.tile = placement (board a b) := by
  have wide : 2 * (a : ℝ) ≤ board a b := le_max_left _ _
  have room : (a : ℝ) + 2 + (b - 2 : ℝ) * ρ ≤ board a b := le_max_right _ _
  refine ⟨⟨placement (board a b), ?_, ?_⟩, rfl⟩
  · intro t
    rw [← UnitSquare.closure_openTile]
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    rcases t with ⟨r,s,p⟩ | ⟨i,j⟩ <;> intro z hz
    · exact ⟨on_board (valid p).1 wide (cell hz).1, on_board (valid p).2.1 wide (cell hz).2⟩
    · have e := inner hz false false
      have f := inner hz false true
      have g := inner hz true false
      have h := inner hz true true
      simp [wall] at e f g h
      constructor <;> constructor <;> linarith [(abs_lt.mp hbal).1, rho_bounds.1]
  · intro t u ne
    refine Set.disjoint_left.mpr fun {z} hz hu => ne ?_
    rcases t with ⟨r,s,p⟩ | ⟨i,j⟩ <;> rcases u with ⟨r',s',p'⟩ | ⟨i',j'⟩
    · obtain ⟨rfl, x⟩ := axis (valid p).1 (valid p').1 wide (cell hz).1 (cell hu).1
      obtain ⟨rfl, y⟩ := axis (valid p).2.1 (valid p').2.1 wide (cell hz).2 (cell hu).2
      rw [unique (Prod.ext x y)]
    · exact (separate room hz hu).elim
    · exact (separate room hu hz).elim
    · rw [same_level (diamond hz).1 (diamond hu).1, same_level (diamond hz).2 (diamond hu).2]

theorem board_lt {a b : ℕ} (h : |(a : ℝ) - b * ρ| < 1) :
    board a b < a + 1 + b * ρ := by
  exact max_lt (by linarith [(abs_lt.mp h).2]) (by linarith [rho_bounds.1])

theorem count {a b : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) :
    Fintype.card (Index a b) + 4 * b = 2 * a * (a + 1) + b ^ 2 + 4 * a := by
  have g (t : ℕ) : 2 * ∑ i ∈ Finset.range t, (i + 1) = t * (t + 1) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ]; nlinarith
  simp only [Index, Corner, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  have e : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have f : b - 2 + 2 = b := Nat.sub_add_cancel (by omega)
  nlinarith [g a, congrArg (fun x : ℕ => x ^ 2) f]

theorem example668 :
    Fintype.card (Index 13 18) = 668 ∧ board 13 18 = 15 + 8 * √2 ∧ board 13 18 < 14 + 9 * √2 := by
  have h := count (a := 13) (b := 18) (by decide) (by decide)
  refine ⟨by omega, ?_⟩
  have r := rho_bounds
  unfold ρ at r
  unfold board ρ
  rw [max_eq_right (by push_cast; linarith)]
  push_cast
  constructor <;> linarith

end SquarePacking.Goebel.Ring
