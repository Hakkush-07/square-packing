module

public import SquarePacking.HypercubePacking.CapProfile
public import SquarePacking.HypercubePacking.FaceTransfer
public import SquarePacking.HypercubePacking.HeightSections
public import SquarePacking.HypercubePacking.SquareExtraction
public import SquarePacking.HypercubePacking.Plane
public import SquarePacking.HypercubePacking.SectionProfile
public import SquarePacking.HypercubePacking.Strip
public import SquarePacking.HypercubePacking.Transfer
public import SquarePacking.HypercubePacking.WallRigidity
public import SquarePacking.CubePacking
public import SquarePacking.CubePacking.WastedVolume
public import SquarePacking.StripMeasure

/-! # Hypercube packing

The orthogonal-frame model agrees with the angle model in the plane and
specializes definitionally to the cube model in dimension three.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.HypercubePacking

/-- One deletion from any square grid of side at least two, in the general model. -/
theorem minimumSide_sq_sub_one {k : ℕ} (hk : 2 ≤ k) : minimumSide 2 (k^2 - 1) = k := by
  rw [minimumSide_two]
  exact StripMeasure.minimumSide_sq_sub_one hk

/-- One deletion from a cube grid. The small box is handled by its middle plane,
and all larger boxes by the strip estimates. -/
theorem minimumSide_cube_sub_one {k : ℕ} (hk : 2 ≤ k) : minimumSide 3 (k^3 - 1) = k := by
  rcases eq_or_lt_of_le hk with rfl | h
  · change CubePacking.minimumSide (2^3 - 1) = 2
    apply (CubePacking.minimumSide_eq_integer_iff (by decide : 0 < 2) (by decide)).mpr
    have h := CubePacking.strictPackingNumber_two_le
    omega
  · exact CubePacking.minimumSide_cube_sub_one_of_strip h

/-- The explicit dimension-three coefficient in the hypercube model. -/
theorem cStar_three_transfer {k : ℕ} (hk : 2 ≤ k) :
    1 + 2 * cStar 2 k / 3 ≤ cStar 3 k := by
  rw [cStar_two (by omega : 0 < k)]
  change 1 + 2 * SquarePacking.cStar k / 3 ≤ CubePacking.cStar k
  have h := CubePacking.cStar_transfer hk
  omega

/-- The wasted-volume comparison in dimension three holds at every real side. -/
theorem minimumWaste_three_transfer {x : ℝ} (hx : 1 ≤ x) :
    minimumWaste 2 x / 3 ≤ minimumWaste 3 x := by
  rw [minimumWaste_two x (by linarith)]
  exact CubePacking.minimumWaste_three_transfer hx

/-- At dimension two the deletion comparison follows already from one deletion. -/
theorem cStar_two_floor_half {k : ℕ} (hk : 2 ≤ k) : 1 + cStar 2 k / 2 ≤ cStar 2 k := by
  have h := (le_cStar_iff (d := 2) (by omega : 0 < k)
    (Nat.one_le_pow 2 k (by omega))).mpr (minimumSide_sq_sub_one hk)
  omega

/-- Single-tile strip estimates suffice for one deletion in all box sizes. -/
theorem minimumSide_pow_sub_one_of_sections {m : ℕ}
    (strip : ∀ k : ℕ, 3 ≤ k → StripEstimates (m + 1) k)
    (middle : ∀ q : UnitCube (m + 2), q.closedTile ⊆ container (m + 2) 2 →
      2 / (1 + Real.sqrt 2) ≤ MeasureTheory.volume.real (q.sectionAt 1))
    {k : ℕ} (hk : 2 ≤ k) : minimumSide (m + 2) (k ^ (m + 2) - 1) = k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · exact minimumSide_pow_sub_one_of_middle middle
  · exact minimumSide_pow_sub_one_of_strip hk (strip k hk)

/-- Local section and wall-gap estimates imply a single positive transfer
coefficient for the deletion threshold at every integer side. -/
theorem cStar_transfer_of_local_estimates {m : ℕ} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (wall : ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ) (P : Packing (m + 2) (Fin n) x)
      (r : Point m), r ∈ faceWindow m → Nonempty (LocalFaceEstimates P r L R))
    (strip : ∀ k : ℕ, 3 ≤ k → StripEstimates (m + 1) k)
    (middle : ∀ q : UnitCube (m + 2), q.closedTile ⊆ container (m + 2) 2 →
      2 / (1 + Real.sqrt 2) ≤ MeasureTheory.volume.real (q.sectionAt 1)) :
    ∃ a > (0 : ℝ), ∀ k : ℕ, 2 ≤ k →
      1 + ⌊a * (cStar 2 k : ℝ)⌋₊ ≤ cStar (m + 2) k := by
  obtain ⟨C, hC, hw⟩ := waste_transfer_of_local_wall_estimates hL hR wall
  refine ⟨C / 2, by positivity, fun k hk => ?_⟩
  rw [cStar_two (by omega : 0 < k)]
  exact cStar_transfer_of_waste_and_one_deletion hC hw
    (fun _ => minimumSide_pow_sub_one_of_sections strip middle) hk

end SquarePacking.HypercubePacking
