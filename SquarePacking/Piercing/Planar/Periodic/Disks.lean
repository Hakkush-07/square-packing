module

public import SquarePacking.Piercing.Density
public import SquarePacking.Piercing.Planar.Frame
public import SquarePacking.Piercing.Planar.Charge.Heron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Periodic marks in the coordinates of an edge

An orthogonal change of coordinates preserves the hitting property. In the
frame of a triangle edge, a square centred at the circumcentre bounds the
radius of every open disk containing no periodic marks.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

/-- All translates of the motif, including marks in neighbouring cells. -/
def marked (P : PeriodicCover 2) : Set (Point 2) :=
  {p | ∃ x ∈ P.marks, ∃ v : P.periods, p = x + v.val}

/-- Move the edge midpoint to the origin and express the marks in its frame. -/
def localMarks (P : PeriodicCover 2) (R : Frame) (o : Point 2) : Set (Point 2) :=
  (fun x => project R (x - o)) '' marked P

theorem marked_hit (P : PeriodicCover 2) (q : UnitCube 2) :
    ∃ z ∈ marked P, z ∈ q.closedTile := by
  obtain ⟨x, hx, v, hv⟩ := P.hit q
  exact ⟨_, ⟨x, hx, v, rfl⟩, hv⟩

private theorem local_hit_iff (R : Frame) (o x : Point 2) (q : UnitCube 2) :
    project R (x - o) ∈ q.closedTile ↔
      x ∈ (square (R.trans q.orientation.symm) (o + project R.symm q.center)).closedTile := by
  have eq : q.coord (project R (x - o)) =
      (square (R.trans q.orientation.symm) (o + project R.symm q.center)).coord x := by
    change (q.orientation.symm (WithLp.toLp 2 (project R (x - o) - q.center))).ofLp =
      ((R.trans q.orientation.symm)
        (WithLp.toLp 2 (x - (o + project R.symm q.center)))).ofLp
    rw [← sub_sub]
    simp [project]
  rw [UnitCube.mem_closedTile, UnitCube.mem_closedTile, eq]

/-- Every local unit square pulls back to an allowed square of the original plane. -/
theorem localMarks_hit (P : PeriodicCover 2) (R : Frame) (o : Point 2) (q : UnitCube 2) :
    ∃ z ∈ localMarks P R o, z ∈ q.closedTile := by
  obtain ⟨x, hx, hit⟩ := marked_hit P
    (square (R.trans q.orientation.symm) (o + project R.symm q.center))
  exact ⟨_, ⟨x, hx, rfl⟩, (local_hit_iff R o x q).mpr hit⟩

variable {P : PeriodicCover 2} {R : Frame} {o : Point 2}

/-- An empty disk has radius at most half a unit square's diagonal. -/
theorem radius_bound {t p : ℝ} (h : EmptyCircumdisk (localMarks P R o) t p) :
    t ^ 2 / 4 + p ^ 2 ≤ 1 / 2 := by
  let q : UnitCube 2 := ⟨![0, p], .refl ℝ _⟩
  obtain ⟨z, hz, hit⟩ := localMarks_hit P R o q
  have hx : |z 0 - 0| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit 0
  have hy : |z 1 - p| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit 1
  have bound {a : ℝ} (ha : |a| ≤ 1 / 2) : a ^ 2 ≤ 1 / 4 := by
    linarith only [pow_le_pow_left₀ (abs_nonneg _) ha 2, sq_abs a]
  rw [sub_zero] at hx
  linarith only [h z hz, bound hx, bound hy]

/-- Heron's formula turns the empty-disk bound into the side-length
form of the circumradius inequality. -/
theorem radius_of_empty {a b c A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 < A) (hh : Heron a b c A)
    (h : EmptyCircumdisk (localMarks P R o) c (sideHeight c a b A)) :
    a * b * c ≤ 2 * Real.sqrt 2 * A := by
  have bound := radius_bound h
  unfold sideHeight at bound
  field_simp at bound
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg ha hb) hc) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold Heron at hh
  linarith only [bound, congrArg (fun x : ℝ => c ^ 2 * x) hh]

end SquarePacking.Piercing.Planar
