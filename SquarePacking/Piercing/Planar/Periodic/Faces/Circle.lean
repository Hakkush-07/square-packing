module

public import SquarePacking.Piercing.Planar.Periodic.Delaunay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Empty circles to the left of a directed chord

Move the centre on the perpendicular bisector up to the first contact
with a mark on the left. Several marks may arrive together, but the
centre is unique. If the centre could move at all, the chord supports
the entire set of marks on the resulting circle.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

/-- Signed double area. A positive value puts `z` to the left of `xy`. -/
def turn (x y z : Point 2) : ℝ :=
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

/-- The mark `x` lies on the boundary of the maximal empty disk at `c`. -/
def OnEmpty (P : PeriodicCover 2) (c x : Point 2) : Prop :=
  x ∈ marked P ∧ ∀ p ∈ marked P, distanceSq x c ≤ distanceSq p c

theorem turn_cycle (x y z : Point 2) : turn x y z = turn y z x := by
  unfold turn
  ring

theorem turn_swap (x y z : Point 2) : turn x y z = -turn y x z := by
  unfold turn
  ring

variable {P : PeriodicCover 2} {x y z w c d : Point 2}

theorem OnEmpty.eq (cx : OnEmpty P c x) (cy : OnEmpty P c y) :
    distanceSq x c = distanceSq y c :=
  le_antisymm (cx.2 _ cy.1) (cy.2 _ cx.1)

theorem distanceSq_pos (hxy : x ≠ y) : 0 < distanceSq x y := by
  unfold distanceSq
  apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro h
  have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  simp only [sq_eq_zero_iff, sub_eq_zero] at hz
  exact hxy (funext (Fin.forall_fin_two.mpr hz))

/-- Rotate the chord to the horizontal axis, with the left side above it. -/
theorem oriented_edge_frame {t : ℝ} (ht : 0 < t) (hd : distanceSq x y = t ^ 2) :
    let o : Point 2 := fun i => (x i + y i) / 2
    ∃ R : Frame, project R (x - o) = ![-t / 2, 0] ∧
      project R (y - o) = ![t / 2, 0] ∧ ∀ z, turn x y z = t * project R (z - o) 1 := by
  let a := (y 0 - x 0) / t
  let b := (x 1 - y 1) / t
  unfold distanceSq at hd
  have h : a ^ 2 + b ^ 2 = 1 := by
    unfold a b
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity)]
    linarith only [hd]
  let R := Frame.ofCosSin a b h
  let o : Point 2 := fun i => (x i + y i) / 2
  have horiz (z : Point 2) :
      project R (z - o) 0 = a * (z 0 - o 0) - b * (z 1 - o 1) := rfl
  have vert (z : Point 2) :
      project R (z - o) 1 = b * (z 0 - o 0) + a * (z 1 - o 1) := rfl
  refine ⟨R, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [horiz, vert, o, a, b] <;> field_simp <;> linarith only [hd]
  · funext i
    fin_cases i <;> simp [horiz, vert, o, a, b] <;> field_simp <;> linarith only [hd]
  · intro z
    rw [vert, turn]
    unfold a b o
    field_simp
    ring

/-- One extreme of the empty-centre interval is attained by a third
mark strictly to the left of the directed chord. -/
theorem left_center (hw : Wide P) (hxy : x ≠ y) (h : SharesEmptyCircle (marked P) x y) :
    ∃ c z, OnEmpty P c x ∧ OnEmpty P c y ∧ OnEmpty P c z ∧ 0 < turn x y z := by
  let t := Real.sqrt (distanceSq x y)
  have ht : 0 < t := Real.sqrt_pos.mpr (distanceSq_pos hxy)
  let o : Point 2 := fun i => (x i + y i) / 2
  obtain ⟨R, hx, hy, sign⟩ := oriented_edge_frame ht (Real.sq_sqrt (distanceSq_pos hxy).le).symm
  obtain ⟨_, h₀⟩ := disk_in_frame ht h hx hy
  obtain ⟨_, u, lp, pu, interval, _, _, ⟨z, hz, rfl⟩, pos, circle⟩ := empty_heights hw h₀
  have empty := (interval u).mpr ⟨lp.trans pu, le_rfl⟩
  let c := o + project R.symm ![0, u]
  have hc : project R (c - o) = ![0, u] := by simp [c, project]
  have dist (v : Point 2) : distanceSq v c =
      project R (v - o) 0 ^ 2 + (project R (v - o) 1 - u) ^ 2 := by
    have hd := project_sq R (v - o) (c - o)
    rw [hc] at hd
    simpa [distanceSq] using hd.symm
  have on (v) (hv : v ∈ marked P) (hcirc : onChordCircle t u (project R (v - o))) :
      OnEmpty P c v := by
    refine ⟨hv, fun w hw' => ?_⟩
    rw [dist, dist, ← hcirc]
    exact empty _ ⟨w, hw', rfl⟩
  refine ⟨c, z, on _ h.1 ?_, on _ h.2.1 ?_, on _ hz circle, ?_⟩
  · rw [hx]; simp [onChordCircle]; ring
  · rw [hy]; simp [onChordCircle]; ring
  · rw [sign]
    exact mul_pos ht pos

/- The difference of two admissible centres is perpendicular to the chord.
Taking its scalar product with z − w is equivalent to comparing signed areas. -/
private theorem turn_product (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (dx : OnEmpty P d x) (dy : OnEmpty P d y) (z w : Point 2) :
    (turn x y c - turn x y d) * (turn x y z - turn x y w) =
      distanceSq x y * ((c 0 - d 0) * (z 0 - w 0) + (c 1 - d 1) * (z 1 - w 1)) := by
  have normal : (y 0 - x 0) * (c 0 - d 0) + (y 1 - x 1) * (c 1 - d 1) = 0 := by
    have h := cx.eq cy
    have h' := dx.eq dy
    unfold distanceSq at h h'
    linarith only [h, h']
  unfold turn distanceSq
  linear_combination -((y 0 - x 0) * (z 0 - w 0) + (y 1 - x 1) * (z 1 - w 1)) * normal

private theorem turn_product_nonneg (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (cz : OnEmpty P c z) (dx : OnEmpty P d x) (dy : OnEmpty P d y) :
    0 ≤ (turn x y c - turn x y d) * turn x y z := by
  have h := turn_product cx cy dx dy z x
  rw [show turn x y x = 0 by simp [turn], sub_zero] at h
  rw [h]
  refine mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  have h₁ := cx.eq cz
  have h₂ := dx.2 _ cz.1
  unfold distanceSq at h₁ h₂
  linarith only [h₁, h₂]

/-- A circle with a mark on the left has strictly greater signed centre
height than every other empty circle through the same chord. -/
theorem left_center_max (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (cz : OnEmpty P c z) (hz : 0 < turn x y z)
    (dx : OnEmpty P d x) (dy : OnEmpty P d y) (hcd : c ≠ d) :
    turn x y d < turn x y c := by
  have le := sub_nonneg.mp (nonneg_of_mul_nonneg_left (turn_product_nonneg cx cy cz dx dy) hz)
  refine lt_of_le_of_ne le fun he => ?_
  have hxy : x ≠ y := by rintro rfl; simp [turn] at hz
  have h := turn_product cx cy dx dy c d
  rw [he, sub_self, zero_mul, ← sq, ← sq] at h
  exact (mul_pos (distanceSq_pos hxy) (distanceSq_pos hcd)).ne h

/-- The third mark on the left need not be unique, but the centre is. -/
theorem left_center_unique (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (cz : OnEmpty P c z) (hz : 0 < turn x y z)
    (dx : OnEmpty P d x) (dy : OnEmpty P d y)
    (dw : OnEmpty P d w) (hw : 0 < turn x y w) : c = d := by
  by_contra ne
  exact (left_center_max cx cy cz hz dx dy ne).not_ge
    (left_center_max dx dy dw hw cx cy (Ne.symm ne)).le

/-- If the perpendicular bisector admits another empty centre then all
marks on the leftmost circle are in the closed left half-plane. -/
theorem left_center_nonneg (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (cz : OnEmpty P c z) (hz : 0 < turn x y z)
    (dx : OnEmpty P d x) (dy : OnEmpty P d y) (hcd : c ≠ d)
    (cw : OnEmpty P c w) : 0 ≤ turn x y w :=
  nonneg_of_mul_nonneg_right (turn_product_nonneg cx cy cw dx dy)
    (sub_pos.mpr (left_center_max cx cy cz hz dx dy hcd))

end SquarePacking.Piercing.Planar
