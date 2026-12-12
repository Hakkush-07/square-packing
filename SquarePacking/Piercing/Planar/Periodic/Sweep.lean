module

public import SquarePacking.Piercing.Planar.Periodic.Triple
public import SquarePacking.Piercing.Planar.Periodic.Average
public import SquarePacking.Piercing.Planar.Triangle.Bounds

/-! # Averaging the periodic face contributions over square orientations

At one orientation, the areas of the edge and face regions are the
pair and triple overlaps. After averaging over translations, the sum
has a continuous expression in the angle through the projected lengths.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory Set

def vertexRegion (R : Frame) (p : Point 2) := (square R p).closedTile

def edgeRegion (R : Frame) (v : Fin 3 → Point 2) (i : Fin 3) :=
  (square R (v i)).closedTile ∩ (square R (v (i + 1))).closedTile

def faceRegion (R : Frame) (v : Fin 3 → Point 2) :=
  (square R (v 0)).closedTile ∩ (square R (v 1)).closedTile ∩ (square R (v 2)).closedTile

private theorem vertex_area (R : Frame) (p : Point 2) :
    MeasurableSet (vertexRegion R p) ∧ volume (vertexRegion R p) = 1 :=
  ⟨(square R p).isClosed_closedTile.measurableSet, (square R p).volume_closedTile⟩

private theorem edge_finite (R : Frame) (v : Fin 3 → Point 2) (i : Fin 3) :
    MeasurableSet (edgeRegion R v i) ∧ volume (edgeRegion R v i) < ⊤ := by
  refine ⟨(vertex_area R (v i)).1.inter (vertex_area R (v (i + 1))).1, ?_⟩
  exact (measure_mono inter_subset_left).trans_lt (by simp)

private theorem face_finite (R : Frame) (v : Fin 3 → Point 2) :
    MeasurableSet (faceRegion R v) ∧ volume (faceRegion R v) < ⊤ := by
  refine ⟨(edge_finite R v 0).1.inter (vertex_area R (v 2)).1, ?_⟩
  exact (measure_mono inter_subset_right).trans_lt (by simp)

private theorem projected_span (x f : Fin 3 → ℝ) (h : ∀ j, |x j - x (j + 1)| = f j) :
    span3 (x 0) (x 1) (x 2) = (∑ j, f j) / 2 := by
  rw [Fin.sum_univ_three, ← h 0, ← h 1, ← h 2]
  rfl

theorem contribution_regions (R : Frame) (v : Fin 3 → Point 2) (T : Face) (θ : ℝ)
    (hu : ∀ j, |project R (v j) 0 - project R (v (j + 1)) 0| = T.u θ j)
    (hv : ∀ j, |project R (v j) 1 - project R (v (j + 1)) 1| = T.v θ j) :
    (∑ j, volume.real (edgeRegion R v j)) - 2 * volume.real (faceRegion R v) =
      T.contribution θ := by
  have h₀ := projected_span (fun j => project R (v j) 0) (T.u θ) hu
  have h₁ := projected_span (fun j => project R (v j) 1) (T.v θ) hv
  simp only [edgeRegion, faceRegion, pair_area, triple_area, hu, hv, h₀, h₁,
    Face.contribution, Face.triple, Face.width, Face.spanY]

/-- The Euler inequality at every translation and orientation gives the
bound on the sum of the face overlaps over one period. -/
theorem sweep {P : PeriodicCover 2} {n m : ℕ} (sites : Fin n → Point 2)
    (v : Fin m → Fin 3 → Point 2) (T : Fin m → Face) (R : ℝ → Frame)
    (hu : ∀ θ i j, |project (R θ) (v i j) 0 - project (R θ) (v i (j + 1)) 0| = (T i).u θ j)
    (hv : ∀ θ i j, |project (R θ) (v i j) 1 - project (R θ) (v i (j + 1)) 1| = (T i).v θ j)
    (euler : ∀ θ, EulerAt P (fun k => vertexRegion (R θ) (sites k))
      (fun i => edgeRegion (R θ) (v i)) (fun i => faceRegion (R θ) (v i))) :
    (∑ i, (T i).S) ≤ 2 * ((n : ℝ) - (volume P.cell).toReal) := by
  have bound (θ : ℝ) :
      (∑ i, (T i).contribution θ) ≤ 2 * ((n : ℝ) - (volume P.cell).toReal) := by
    have h := average_euler (fun k => vertex_area (R θ) (sites k))
      (fun i => edge_finite (R θ) (v i)) (fun i => face_finite (R θ) (v i)) (euler θ)
    simpa only [fun i => contribution_regions (R θ) (v i) (T i) θ (hu θ i) (hv θ i)] using h
  have hc (i : Fin m) := (T i).contribution_continuous
  have h := mean_mono (continuous_finsetSum _ fun i _ => hc i) continuous_const bound
  rw [mean_sum (fun i => (T i).contribution) hc, mean_const] at h
  simpa only [Face.mean_contribution] using h

end SquarePacking.Piercing.Planar
