module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Triangulation
public import SquarePacking.Piercing.Planar.Periodic.Equality.Lifts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Unit faces force a triangular lattice

Crossing adjacent edges of a unit equilateral face produces its translates
by the edge vectors. Starting from a single face gives a whole triangular
lattice of marks. Separation then rules out any additional marks.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {x y z : Point 2}

/-- Pull a square centred at the test point back to the standard lattice.
Its circumradius is strictly smaller than one. -/
private theorem close_lattice (R : Frame) (x p : Point 2) :
    ∃ m n : ℤ, distanceSq (x + project R (triangularPoint m n)) p < 1 := by
  let v := project R.symm (p - x)
  obtain ⟨m, n, hit⟩ := triangular_hit (⟨v, .refl ℝ _⟩ : UnitCube 2)
  have bound {a : ℝ} (ha : |a| ≤ 1 / 2) : a ^ 2 ≤ 1 / 4 := by
    linarith only [pow_le_pow_left₀ (abs_nonneg _) ha 2, sq_abs a]
  have h₀ : |triangularPoint m n 0 - v 0| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit 0
  have h₁ : |triangularPoint m n 1 - v 1| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit 1
  have eq := project_sq R (triangularPoint m n) v
  rw [show project R v = p - x by simp [v, project]] at eq
  refine ⟨m, n, ?_⟩
  simp only [distanceSq, Pi.add_apply, Pi.sub_apply] at eq ⊢
  linarith only [eq, bound h₀, bound h₁]

section

variable (hw : Wide P) (units : ∀ ⦃x y z⦄, DTriangle P x y z → unitApart x y)

include hw units

private theorem reflected (f : DTriangle P x y z) : DTriangle P y x (x + y - z) := by
  obtain ⟨w, g⟩ := f.opposite hw
  have hne : w ≠ z := by
    rintro rfl
    have pos := g.pos
    rw [turn_swap] at pos
    linarith only [pos, f.pos]
  have h := unit_reflection (units f) (units f.cycle.cycle).symm (units f.cycle)
    (units g.cycle) (units g.cycle.cycle).symm hne
  rwa [← h]

private theorem edge_step (f : DTriangle P x y z) :
    DTriangle P (x + (y - x)) (y + (y - x)) (z + (y - x)) := by
  have g := reflected hw units f.cycle
  have k := reflected hw units g.cycle
  convert k.cycle using 1 <;> abel

private theorem edge_translate (f : DTriangle P x y z) (m : ℤ) :
    DTriangle P (x + m • (y - x)) (y + m • (y - x)) (z + m • (y - x)) := by
  induction m using Int.induction_on with
  | zero => simpa using f
  | succ n ih =>
    have hs := edge_step hw units ih
    rw [add_sub_add_right_eq_sub] at hs
    simpa only [add_zsmul, one_zsmul, ← add_assoc] using hs
  | pred n ih =>
    -- The other two directed edges sum to the negative of the first.
    have hs := edge_step hw units ih.cycle
    have ht := edge_step hw units hs.cycle
    simp only [sub_zsmul, one_zsmul]
    convert ht.cycle using 1 <;> abel

private theorem span_mem (f : DTriangle P x y z) (m n : ℤ) :
    x + m • (y - x) + n • (z - x) ∈ marked P := by
  have g := edge_translate hw units f m
  have k := edge_translate hw units g.cycle.cycle (-n)
  rw [add_sub_add_right_eq_sub, neg_smul, ← smul_neg, neg_sub] at k
  exact k.cycle.vertex

end

/-- One unit face and propagation give a lattice. Every other mark would
violate the separation bound at a nearby lattice point. -/
theorem eq_triangular_of_units (hw : Wide P)
    (units : ∀ ⦃x y z⦄, DTriangle P x y z → unitApart x y)
    (sep : ∀ ⦃x y⦄, x ∈ marked P → y ∈ marked P → x ≠ y → 1 ≤ distanceSq x y) :
    IsTriangular (marked P) := by
  obtain ⟨x, hx, _⟩ := marked_hit P (⟨0, .refl ℝ _⟩ : UnitCube 2)
  obtain ⟨y, z, f⟩ := incident_triangle hw hx
  obtain ⟨R, hR⟩ := lattice_frame (units f) (units f.cycle.cycle).symm (units f.cycle)
  have mem (m n : ℤ) : x + project R (triangularPoint m n) ∈ marked P := by
    rw [← hR]
    exact span_mem hw units f m n
  refine ⟨x, R, Set.Subset.antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨m, n, hclose⟩ := close_lattice R x p
    refine ⟨m, n, ?_⟩
    by_contra ne
    exact hclose.not_ge (sep (mem m n) hp (Ne.symm ne))
  · rintro p ⟨m, n, rfl⟩
    exact mem m n

/-- An open unit square centred halfway along a lattice edge misses
the entire triangular lattice, including the endpoints of the edge. -/
theorem IsTriangular.misses_open {S : Set (Point 2)} (h : IsTriangular S) :
    ∃ q : UnitCube 2, ∀ p ∈ S, p ∉ q.openTile := by
  obtain ⟨a, R, rfl⟩ := h
  let o : Point 2 := ![1/2, 0]
  let q : UnitCube 2 := ⟨a + project R o, R⟩
  refine ⟨q, ?_⟩
  rintro _ ⟨m,n,rfl⟩ hit
  have inside := UnitCube.mem_openTile.mp hit
  have coords : q.coord (a + project R (triangularPoint m n)) = triangularPoint m n - o := by
    change project R.symm (a + project R (triangularPoint m n) - (a + project R o)) = _
    rw [add_sub_add_left_eq_sub]
    simp [project]
  simp only [coords] at inside
  have row : |(n : ℝ) * rowSpacing - 0| < 1/2 := inside 1
  have col : |(m : ℝ) + n/2 - 1/2| < 1/2 := inside 0
  rw [sub_zero, abs_mul, abs_of_pos rowSpacing_pos] at row
  have hn : n = 0 := by
    by_contra hn
    have one : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have half : 1/2 < rowSpacing := by nlinarith [rowSpacing_pos, rowSpacing_sq]
    linarith only [half, row, mul_le_mul_of_nonneg_right one rowSpacing_pos.le]
  rw [hn, Int.cast_zero, zero_div, add_zero, abs_lt] at col
  have lo : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hi : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

end SquarePacking.Piercing.Planar
