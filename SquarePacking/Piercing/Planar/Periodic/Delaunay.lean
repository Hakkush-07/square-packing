module

public import SquarePacking.Piercing.Planar.Periodic.EdgeFrame
public import SquarePacking.Piercing.Planar.Periodic.Neighbours

/-! # From a pair of nearest sites to opposite triangles

The pair may belong to a larger cocircular set. The fan in Faces.Fan
chooses the diagonals consistently under period translations.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

def distanceSq (x y : Point 2) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2

/-- Two marks lie on an empty circle if they both minimize the squared
distance to its centre. The definition allows further ties. -/
def SharesEmptyCircle (S : Set (Point 2)) (x y : Point 2) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∃ c : Point 2, distanceSq x c = distanceSq y c ∧
    ∀ z ∈ S, distanceSq x c ≤ distanceSq z c

variable {P : PeriodicCover 2} {x y o : Point 2} {t : ℝ} {R : Frame}

private theorem shifted (R : Frame) (o z c : Point 2) :
    distanceSq (project R (z - o)) (project R (c - o)) = distanceSq z c := by
  rw [distanceSq, project_sq]
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right, distanceSq]

theorem disk_in_frame (ht : 0 < t) (hc : SharesEmptyCircle (marked P) x y)
    (hx : project R (x - o) = ![-t / 2, 0]) (hy : project R (y - o) = ![t / 2, 0]) :
    ∃ p, EmptyCircumdisk (localMarks P R o) t p := by
  obtain ⟨_, _, c, he, hmin⟩ := hc
  let u := project R (c - o)
  rw [← shifted R o x c, ← shifted R o y c, hx, hy] at he
  change (-t / 2 - u 0) ^ 2 + (0 - u 1) ^ 2 =
    (t / 2 - u 0) ^ 2 + (0 - u 1) ^ 2 at he
  have hu : u 0 = 0 := (mul_eq_zero.mp
    (show t * u 0 = 0 by linarith only [he])).resolve_left ht.ne'
  refine ⟨u 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hmin z hz
  rw [← shifted R o x c, ← shifted R o z c, hx] at h
  change (-t / 2 - u 0) ^ 2 + (0 - u 1) ^ 2 ≤
    (project R (z - o) 0 - u 0) ^ 2 + (project R (z - o) 1 - u 1) ^ 2 at h
  rw [hu] at h
  change _ ≤ project R (z - o) 0 ^ 2 + (project R (z - o) 1 - u 1) ^ 2
  linarith only [h]

/-- In a wide period cover each site has a nearest distinct neighbour.
A square one unit to the right supplies a candidate within distance two. -/
theorem nearest_other (hw : Wide P) (x : Point 2) :
    ∃ y ∈ marked P, 0 < distanceSq x y ∧
      ∀ z ∈ marked P, 0 < distanceSq x z → distanceSq x y ≤ distanceSq x z := by
  classical
  let F : Frame := .refl ℝ _
  let C := {z ∈ marked P | distanceSq x z ≤ 4}
  have finite : C.Finite := by
    refine ((finite_near hw F x).image (fun u => u + x)).subset ?_
    rintro z ⟨hz, hd⟩
    refine ⟨z - x, ⟨⟨z, hz, rfl⟩, ?_⟩, sub_add_cancel _ _⟩
    simp only [Pi.sub_apply]
    unfold distanceSq at hd
    linarith only [hd]
  let A := finite.toFinset.filter fun z => 0 < distanceSq x z
  have mem (z) : z ∈ A ↔ (z ∈ marked P ∧ distanceSq x z ≤ 4) ∧ 0 < distanceSq x z := by
    simp [A, C]
  let q : UnitCube 2 := ⟨x + ![1, 0], F⟩
  obtain ⟨w, hw', hit⟩ := marked_hit P q
  have h₀ : |w 0 - (x 0 + 1)| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit 0
  have h₁ : |w 1 - (x 1 + 0)| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit 1
  have ax := abs_le.mp h₀
  have ay := abs_le.mp h₁
  have dx := sq_le_sq' (a := w 0 - x 0) (b := (1.5 : ℝ)) (by linarith) (by linarith)
  have dy := sq_le_sq' (a := w 1 - x 1) (b := (0.5 : ℝ)) (by linarith) (by linarith)
  have mw : w ∈ A := by
    apply (mem w).mpr
    refine ⟨⟨hw', ?_⟩, ?_⟩
    · unfold distanceSq
      linarith only [dx, dy]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)
  obtain ⟨y, my, best⟩ := Finset.exists_min_image A (distanceSq x) ⟨w, mw⟩
  obtain ⟨⟨hy, hy'⟩, pos⟩ := (mem y).mp my
  refine ⟨y, hy, pos, fun z hz h => ?_⟩
  rcases le_total (distanceSq x z) 4 with small | large
  · exact best z ((mem z).mpr ⟨⟨hz, small⟩, h⟩)
  · exact hy'.trans large

/-- The disk with a nearest-neighbour segment as diameter is empty. -/
theorem incident_chord (hw : Wide P) (hx : x ∈ marked P) :
    ∃ y, 0 < distanceSq x y ∧ SharesEmptyCircle (marked P) x y := by
  obtain ⟨y, hy, pos, best⟩ := nearest_other hw x
  let m : Point 2 := fun i => (x i + y i) / 2
  refine ⟨y, pos, hx, hy, m, ?_, ?_⟩
  · unfold distanceSq m
    ring
  intro z hz
  rcases lt_or_ge 0 (distanceSq x z) with h | h
  · have h₁ := best z hz h
    unfold distanceSq at h₁
    unfold distanceSq m
    linarith only [h₁, sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1)]
  · have he : z = x := by
      unfold distanceSq at h
      have eq := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
        (le_antisymm h (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      simp only [sq_eq_zero_iff, sub_eq_zero] at eq
      exact (funext (Fin.forall_fin_two.mpr eq)).symm
    rw [he]

/-- Every positive-length chord of an empty circle has candidate
third vertices on both sides. They give two empty circumdisks in a
single frame, with the lower triangle's signed height reversed. -/
theorem opposite_triangles (hw : Wide P) (ht : 0 < t) (hd : distanceSq x y = t ^ 2)
    (hc : SharesEmptyCircle (marked P) x y) :
    let m : Point 2 := fun i => (x i + y i) / 2
    ∃ R : Frame, project R (x - m) = ![-t / 2, 0] ∧ project R (y - m) = ![t / 2, 0] ∧
      ∃ z ∈ localMarks P R m, ∃ w ∈ localMarks P R m, 0 < z 1 ∧ w 1 < 0 ∧
        EmptyCircumdisk (localMarks P R m) t (chordHeight t z) ∧
        EmptyCircumdisk (localMarks P R m) t (-chordHeight t w) := by
  obtain ⟨F, hx, hy⟩ := edge_frame ht hd
  obtain ⟨_, empty⟩ := disk_in_frame ht hc hx hy
  exact ⟨F, hx, hy, paired_neighbours hw ht empty⟩

end SquarePacking.Piercing.Planar
