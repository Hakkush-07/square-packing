module

public import SquarePacking.Finite.Clamping

/-! # Slices and wall depth of a translated square -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Finite

/-- Any two new points on a translated interval are at distance at most the
shift. Otherwise one of them lies between two points of the original interval. -/
private theorem volume_new_chord {s : Set ℝ} (hs : s.OrdConnected) (t : ℝ) :
    volume ({x | x - t ∈ s} \ s) ≤ ENNReal.ofReal |t| := by
  let A := {x | x - t ∈ s} \ s
  have sub_le {x z : ℝ} (hx : x ∈ A) (hz : z ∈ A) : x - z ≤ |t| := by
    by_contra! h
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      exact hz.2 (hs.out hz.1 hx.1 ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos ht] at h
      exact hx.2 (hs.out hz.1 hx.1 ⟨by linarith, by linarith⟩)
  apply (Real.volume_le_diam A).trans (Metric.ediam_le fun x hx z hz => ?_)
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [sub_le hz hx], sub_le hx hz⟩)

/-- Length gained on the horizontal line at height `y`, for every signed shift. -/
theorem horizontal_chord_gain (q : UnitSquare) (t y : ℝ) :
    volume ((fun x : ℝ => (x, y)) ⁻¹' ((q.translate (t, 0)).closedTile \ q.closedTile)) ≤
      ENNReal.ofReal |t| := by
  let line := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ y)
  have h := volume_new_chord (q.convex_closedTile.affine_preimage line).ordConnected t
  convert h using 2
  ext x
  simp [line, UnitSquare.mem_closedTile_translate]

/-- Length gained on the vertical line at abscissa `x`. -/
theorem vertical_chord_gain (q : UnitSquare) (t x : ℝ) :
    volume (Prod.mk x ⁻¹' ((q.translate (0, t)).closedTile \ q.closedTile)) ≤
      ENNReal.ofReal |t| := by
  let line := (AffineMap.const ℝ ℝ x).prod (AffineMap.id ℝ ℝ)
  have h := volume_new_chord (q.convex_closedTile.affine_preimage line).ordConnected t
  convert h using 2
  ext y
  simp [line, UnitSquare.mem_closedTile_translate]

/-- For a nonzero clamp the translated tile touches a wall. Every point of that
tile is within one diagonal of the wall along the normal coordinate. -/
theorem Clamped.depth_le {L t : ℝ} {axis : Point → ℝ} {q : UnitSquare}
    (h : Clamped L axis q t) (ht : t ≠ 0)
    (radius : ∀ p ∈ q.closedTile, |axis p - axis q.center| ≤ √2 / 2)
    {p : Point} (hp : p ∈ q.closedTile) : min (axis p + t) (L - (axis p + t)) ≤ √2 := by
  obtain ⟨z, hz, wall⟩ := h.2.resolve_left ht
  obtain ⟨p₀, p₁⟩ := abs_le.mp (radius p hp)
  obtain ⟨z₀, z₁⟩ := abs_le.mp (radius z hz)
  rcases wall with ⟨_, left⟩ | ⟨_, right⟩
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_right ..).trans (by linarith)

end SquarePacking.Finite
