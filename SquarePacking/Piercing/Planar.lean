module

public import SquarePacking.Piercing.Planar.Periodic
public import SquarePacking.Piercing.Planar.Products

/-! # Piercing arbitrary unit squares in the plane

The unit triangular lattice attains the lower density bound. For the
reverse inequality it suffices to work on square tori of side greater
than four. The periodic faces and the induced graph count are constructed
from the marks, including in the presence of cocircular ties.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real Filter Topology

/-- Construct the mesh and the induced graph inequality simultaneously. -/
theorem periodic_triangulation {P : PeriodicCover 2} {r : ℝ} (hr : 4 < r) (hp : P.GridCell r) :
    ∃ M : Mesh P, M.FiniteEuler := by
  obtain ⟨D⟩ := period_faces hr hp
  have hw := wide_of_grid hr hp
  exact D.mesh hw (D.area_bound hw) (D.euler_bound hw)

/-- Optimal asymptotic density for piercing arbitrary unit squares. -/
theorem density_eq : density 2 = 2 / √3 := by
  refine le_antisymm density_upper ?_
  apply le_density_of_grid 4
  intro P r hr hp
  obtain ⟨M, he⟩ := periodic_triangulation hr hp
  exact M.cost_lower (M.induced_of_finite (wide_of_grid hr hp) he)

/-- The same bounds work for closed hits and interior hits. -/
theorem finite_bounds {L : ℝ} (hL : 1 ≤ L) :
    2 / √3 * (max (L - √2) 0) ^ 2 ≤ closedNumber 2 L ∧
    closedNumber 2 L ≤ interiorNumber 2 L ∧ interiorNumber 2 L ≤ ⌊(2 / √3) * L ^ 2⌋₊ := by
  simpa only [Nat.cast_ofNat, density_eq] using density_bounds 2 hL

theorem product_lower_numeric
    {d : ℕ} {L : ℝ} (hd : 2 ≤ d) (hL : 1 < L) :
    ((⌈L⌉₊ - 1 : ℕ) : ℝ) ^ (d - 2) * (2 / √3) * (max (L - √2) 0) ^ 2 ≤
      (closedNumber d L : ℝ) := by
  rw [← density_eq]
  exact product_lower hd hL

/-- Interior hits in integer squares, the original asymptotic formulation. -/
theorem tendsto_interior :
    Tendsto (fun n : ℕ => (interiorNumber 2 n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (2 / √3)) := by
  rw [← density_eq]
  exact (tendsto_interior_density 2).comp tendsto_natCast_atTop_atTop

/-- Every periodic minimizer is the unit triangular lattice up to isometry.
Enlarging the period allows the same argument for skew lattices and small cells. -/
theorem triangular_of_eq {P : PeriodicCover 2} (eq : P.cost = 2 / √3) :
    IsTriangular (marked P) := by
  obtain ⟨Q, hw, same, le⟩ := wide_cover P
  have opt : Q.cost = density 2 :=
    le_antisymm (le.trans_eq (eq.trans density_eq.symm)) (density_le_periodic Q)
  obtain ⟨D⟩ := optimal_period_faces hw opt
  have units : ∀ ⦃x y z⦄, DTriangle Q x y z → unitApart x y :=
    fun _ _ _ f => unit_delaunay D hw (D.area_bound hw) (D.euler_bound hw)
      (opt.trans density_eq) f
  rw [← same]
  exact eq_triangular_of_units hw units (fun _ _ => unit_separation hw units)

/-- The common limiting constant for closed and interior hits is
attained by periodic sets only for the closed convention. -/
theorem strict_cost_of_interior {P : PeriodicCover 2}
    (hit : ∀ q : UnitCube 2, ∃ p ∈ marked P, p ∈ q.openTile) : 2 / √3 < P.cost := by
  refine lt_of_le_of_ne (density_eq.symm.trans_le (density_le_periodic P)) ?_
  intro eq
  obtain ⟨q, miss⟩ := (triangular_of_eq eq.symm).misses_open
  obtain ⟨p, hp, hin⟩ := hit q
  exact miss p hp hin

end SquarePacking.Piercing.Planar
