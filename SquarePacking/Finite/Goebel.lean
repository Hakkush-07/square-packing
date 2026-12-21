module

public import SquarePacking.Finite.Goebel.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local obstruction for Göbel's square packings

The theorem selects two staircase elbows and one row of the central block.
The hypotheses concern only those squares. The box may translate and the
other squares may be deleted. The indices `i,j` count predecessors in each
leg, one less than the corresponding vertex coordinates.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real Set

/-- Southwest vertex of the original diagonal. -/
def start (i j : ℕ) : Point := ((i : ℝ) + 1, (j : ℝ) + 1)

/-- Northeast vertex of the original diagonal. -/
def finish (i j b : ℕ) : Point :=
  ((start i j).1 + b * (√2 / 2), (start i j).2 + b * (√2 / 2))

/-- Coordinates of the centres along each axis of a centred square grid. -/
def level {b : ℕ} (t : Fin b) : ℝ := t.val + 1 / 2 - (b : ℝ) / 2

/-- The original centre with tilted grid coordinates `u = level t`, `v = level r`. -/
def gridCentre (i j : ℕ) {b : ℕ} (r t : Fin b) : Point :=
  let S := i + (j : ℝ) + 2 + b * (√2 / 2)
  (S / 2 + (level t + level r) * (√2 / 2), S / 2 + (level t - level r) * (√2 / 2))

/-- The selected tiles with their placement in a translated box of side `L`.
The northeast rows use negated coordinates and the columns use swapped axes.
Each centre moves by at most 0.04 and each orientation by at most π/90. -/
structure Selection (i j b k : ℕ) (r : Fin b) (L : ℝ) where
  corner : Point
  sw : Elbow i j corner (start i j)
  ne : Elbow (j + k) (i + k) (-(corner + (L, L))) (-(finish i j b))
  tiles : Fin b → UnitSquare
  angle : ∀ t, |(tiles t).angle - π / 4| ≤ π / 90
  close : ∀ t, Near (tiles t).center (gridCentre i j r t) 0.04
  apart : Pairwise fun u v => Disjoint (tiles u).openTile (tiles v).openTile
  left : ∀ t, Disjoint sw.tile.openTile (tiles t).openTile
  right : ∀ t, Disjoint ne.tile.openTile (halfTurn (tiles t)).openTile

variable {i j b k : ℕ} {r : Fin b} {L : ℝ}

theorem grid_sample (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293)
    (t : Fin b) :
    let z := ((t.val : ℝ) + 1/2) / b
    z ∈ Icc (0 : ℝ) 1 ∧ Near (gridCentre i j r t)
      (along (start i j) (finish i j b) z) 0.293 := by
  let z := ((t.val : ℝ) + 1/2) / b
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  have ht : (t.val : ℝ) + 1 ≤ b := by exact_mod_cast t.isLt
  refine ⟨⟨div_nonneg (by positivity) hb.le, (div_le_iff₀ hb).mpr (by linarith)⟩, ?_⟩
  have hz : z * b = (t.val : ℝ) + 1/2 := div_mul_cancel₀ _ hb.ne'
  let δ := level r - (i - (j : ℝ)) * (√2 / 2)
  have he : gridCentre i j r t - along (start i j) (finish i j b) z =
      (δ * (√2 / 2), -δ * (√2 / 2)) := by
    ext <;> simp only [gridCentre, along, start, finish, Prod.fst_sub, Prod.snd_sub, δ, level]
    · linear_combination -(√2 / 2) * hz +
        ((i - (j : ℝ)) / 4) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    · linear_combination -(√2 / 2) * hz -
        ((i - (j : ℝ)) / 4) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  change (gridCentre i j r t - along (start i j) (finish i j b) z).1 ^ 2 +
    (gridCentre i j r t - along (start i j) (finish i j b) z).2 ^ 2 ≤ 0.293 ^ 2
  rw [he]
  change (δ * (√2 / 2)) ^ 2 + (-δ * (√2 / 2)) ^ 2 ≤ _
  rw [mul_pow, mul_pow, div_pow, neg_sq, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hδ : δ ^ 2 ≤ 0.293 ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  linarith only [hδ]

theorem grid_near (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293)
    (t : Fin b) :
    ∃ z ∈ Icc (0 : ℝ) 1, Near (gridCentre i j r t)
      (along (start i j) (finish i j b) z) 0.293 :=
  ⟨_,grid_sample h t⟩

def Selection.configuration (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293) : Configuration i j b k L where
  corner := C.corner
  p₀ := start i j
  q₀ := finish i j b
  positive := Nat.zero_lt_of_lt r.isLt
  xstep := by simp [finish]
  ystep := by simp [finish]
  sw := C.sw
  ne := C.ne
  tiles := C.tiles
  row := fun t => ⟨C.angle t, gridCentre i j r t, C.close t, grid_near h t⟩
  apart := C.apart
  left := C.left
  right := C.right

/-- Any selected row satisfying the distance margin gives an obstruction. -/
theorem Selection.bound (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293) :
    i + (j : ℝ) + 2 + k + b * (√2 / 2) ≤ L := by
  exact side_lower (C.configuration h)

private theorem rt_bounds : 1.414 ≤ √2 ∧ √2 ≤ 1.415 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]

private theorem margin {n m : ℕ} (hd : i = j + n) (hv : 2 * r.val + 1 = b + m)
    (h : |(m : ℝ) / 2 - n * (√2 / 2)| ≤ 0.293) :
    |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293 := by
  have hd' : (i : ℝ) = j + (n : ℝ) := by exact_mod_cast hd
  have hv' : 2 * (r.val : ℝ) + 1 = b + (m : ℝ) := by exact_mod_cast hv
  rw [hd', add_sub_cancel_left, show level r = (m : ℝ) / 2 from by
    unfold level
    linarith only [hv']]
  exact h

/-- Select a diagonal and a row by parity. The only exceptional pair is
`(1,2)`, where the necessary offset is one half of a unit. -/
theorem row_exists {a : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lo : (a : ℝ) - 1 < b * (√2 / 2)) (hi : b * (√2 / 2) < (a : ℝ) + 1)
    (exc : a ≠ 1 ∨ b ≠ 2) :
    ∃ i j : ℕ, ∃ r : Fin b, i + j + 1 = a ∧
      |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293 := by
  have size : a ≤ b := by
    have h : (a : ℝ) < (b : ℝ) + 1 := by
      linarith only [lo, mul_le_mul_of_nonneg_left (show √2 / 2 ≤ 1 from by
        linarith [rt_bounds.2]) (Nat.cast_nonneg (α := ℝ) b)]
    have : a < b + 1 := by exact_mod_cast h
    omega
  have first : a = 1 → b ≤ 2 := by
    intro h
    subst a
    by_contra! h'
    have h₁ : (3 : ℝ) ≤ b := by exact_mod_cast h'
    norm_num at hi
    nlinarith [rt_bounds.1]
  by_cases h : a % 2 = 1
  · by_cases g : b % 2 = 1
    · refine ⟨a / 2, a / 2, ⟨b / 2, by omega⟩, by omega, ?_⟩
      apply margin (n := 0) (m := 0) (by omega) (by simp only; omega)
      norm_num
    · have : a ≠ 1 := fun e => by have := first e; omega
      refine ⟨a / 2 + 1, a / 2 - 1, ⟨b / 2 + 1, by omega⟩, by omega, ?_⟩
      apply margin (n := 2) (m := 3) (by omega) (by simp only; omega)
      norm_num [abs_le]
      constructor <;> linarith [rt_bounds.1, rt_bounds.2]
  · by_cases g : b % 2 = 1
    · refine ⟨a / 2, a / 2 - 1, ⟨b / 2 + 1, by omega⟩, by omega, ?_⟩
      apply margin (n := 1) (m := 2) (by omega) (by simp only; omega)
      norm_num [abs_le]
      constructor <;> linarith [rt_bounds.1, rt_bounds.2]
    · refine ⟨a / 2, a / 2 - 1, ⟨b / 2, by omega⟩, by omega, ?_⟩
      apply margin (n := 1) (m := 1) (by omega) (by simp only; omega)
      norm_num [abs_le]
      constructor <;> linarith [rt_bounds.1, rt_bounds.2]

/-- A set of `2*a + b + 2*k` specified tiles prevents local compression. -/
theorem staircase_obstruction {a : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lo : (a : ℝ) - 1 < b * (√2 / 2)) (hi : b * (√2 / 2) < (a : ℝ) + 1)
    (exc : a ≠ 1 ∨ b ≠ 2) :
    ∃ i j : ℕ, ∃ r : Fin b, i + j + 1 = a ∧
      ∀ (k : ℕ) (L : ℝ), Selection i j b k r L →
        a + (1 : ℝ) + b * (√2 / 2) + k ≤ L := by
  obtain ⟨i, j, r, h, hr⟩ := row_exists ha hb lo hi exc
  refine ⟨i, j, r, h, fun k L C => ?_⟩
  have h' : (i : ℝ) + j + 1 = a := by exact_mod_cast h
  linarith only [h', C.bound hr]

/-- The diagonal from `(3,2)` and row `v = 1` in the 65-square example,
extended through any number of layers. For `k = 1` this applies to 82 tiles. -/
theorem thirteen_with_layers (C : Selection 2 1 5 k ⟨3, by decide⟩ L) :
    5 + 5 * (√2 / 2) + k ≤ L := by
  have h := C.bound (margin (n := 1) (m := 2) (by decide) (by decide) (by
    norm_num [abs_le]
    constructor <;> linarith [rt_bounds.1, rt_bounds.2]))
  norm_num at h
  linarith only [h]

/-- Four tiles in each elbow and five in the central row already force
the side of the Göbel 65-square configuration throughout this neighbourhood. -/
theorem thirteen_tiles (C : Selection 2 1 5 0 ⟨3, by decide⟩ L) :
    5 + 5 * (√2 / 2) ≤ L := by
  simpa using thirteen_with_layers C

end SquarePacking.Goebel
