module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Circle

/-! # The two empty circumdisks at an oriented edge

The common coordinates put the two endpoints at (±t/2, 0).
The signed height of a circumcentre is measured towards the third
vertex of its triangle, so the second height changes sign.
-/

@[expose] public section

namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

variable {P : PeriodicCover 2} {x y z w c d o : Point 2} {t : ℝ} {R : Frame}

private theorem distance_in_frame (R : Frame) (o x y : Point 2) :
    distanceSq x y = distanceSq (project R (x - o)) (project R (y - o)) := by
  simpa [distanceSq] using (project_sq R (x - o) (y - o)).symm

/-- The projected centre is on the vertical axis. Keep the equality for
the third site as well as the inequality for the full periodic set. -/
private theorem circle_in_frame (ht : 0 < t)
    (hx : project R (x - o) = ![-t / 2, 0]) (hy : project R (y - o) = ![t / 2, 0])
    (cx : OnEmpty P c x) (cy : OnEmpty P c y) (cz : OnEmpty P c z) :
    ∃ p, EmptyCircumdisk (localMarks P R o) t p ∧ onChordCircle t p (project R (z - o)) := by
  let u := project R (c - o)
  have eq := cx.eq cy
  rw [distance_in_frame R o x, distance_in_frame R o y, hx, hy] at eq
  change (-t / 2 - u 0) ^ 2 + (0 - u 1) ^ 2 = (t / 2 - u 0) ^ 2 + (0 - u 1) ^ 2 at eq
  have hu : u 0 = 0 := (mul_eq_zero.mp
    (show t * u 0 = 0 by linarith only [eq])).resolve_left ht.ne'
  have dist (v : Point 2) :
      distanceSq v c = project R (v - o) 0 ^ 2 + (project R (v - o) 1 - u 1) ^ 2 := by
    rw [distance_in_frame R o]
    change (project R (v - o) 0 - u 0) ^ 2 + (project R (v - o) 1 - u 1) ^ 2 = _
    rw [hu, sub_zero]
  have rad : distanceSq x c = t ^ 2 / 4 + u 1 ^ 2 := by
    rw [dist, hx]
    change (-t / 2) ^ 2 + (0 - u 1) ^ 2 = _
    ring
  refine ⟨u 1, ?_, rad.symm.trans ((cx.eq cz).trans (dist z))⟩
  rintro _ ⟨v, hv, rfl⟩
  exact rad.symm.trans_le ((cx.2 v hv).trans_eq (dist v))

/-- The two triangles sharing an edge give the paired disk condition
in a single frame, including when their circumcentres coincide. -/
theorem paired_disks (cx : OnEmpty P c x) (cy : OnEmpty P c y) (cz : OnEmpty P c z)
    (dx : OnEmpty P d x) (dy : OnEmpty P d y) (dw : OnEmpty P d w)
    (hz : 0 < turn x y z) (hw : 0 < turn y x w) :
    ∃ R : Frame,
      let S := localMarks P R (fun i => (x i + y i) / 2)
      let t := √(distanceSq x y)
      EmptyCircumdisk S t
        (sideHeight t (√(distanceSq x z)) (√(distanceSq y z)) (turn x y z / 2)) ∧
      EmptyCircumdisk S t
        (-sideHeight t (√(distanceSq x w)) (√(distanceSq y w)) (turn y x w / 2)) := by
  let t := √(distanceSq x y)
  let o : Point 2 := fun i => (x i + y i) / 2
  have xy : x ≠ y := by rintro rfl; simp [turn] at hz
  have ht : 0 < t := sqrt_pos.mpr (distanceSq_pos xy)
  obtain ⟨R, hx, hy, sign⟩ := oriented_edge_frame ht (sq_sqrt (distanceSq_pos xy).le).symm
  have left (v : Point 2) :
      distanceSq x v = (project R (v - o) 0 + t / 2) ^ 2 + project R (v - o) 1 ^ 2 := by
    rw [distance_in_frame R o, hx]
    change (-t / 2 - project R (v - o) 0) ^ 2 + (0 - project R (v - o) 1) ^ 2 = _
    ring
  have right (v : Point 2) :
      distanceSq y v = (project R (v - o) 0 - t / 2) ^ 2 + project R (v - o) 1 ^ 2 := by
    rw [distance_in_frame R o, hy]
    change (t / 2 - project R (v - o) 0) ^ 2 + (0 - project R (v - o) 1) ^ 2 = _
    ring
  obtain ⟨_, upper, z_on⟩ := circle_in_frame ht hx hy cx cy cz
  obtain ⟨_, lower, w_on⟩ := circle_in_frame ht hx hy dx dy dw
  have above : 0 < project R (z - o) 1 :=
    pos_of_mul_pos_right ((sign z) ▸ hz : 0 < t * project R (z - o) 1) ht.le
  have rev : turn y x w = -t * project R (w - o) 1 := by
    rw [turn_swap, sign, neg_mul]
  have below : project R (w - o) 1 < 0 := by
    by_contra! h
    exact hw.not_ge (rev.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) h))
  refine ⟨R, ?_, ?_⟩
  · rw [left z, right z, sign, chord_height ht above z_on]
    exact upper
  · rw [left w, right w, rev, chord_height_below ht below w_on, neg_neg]
    exact lower

end SquarePacking.Piercing.Planar
