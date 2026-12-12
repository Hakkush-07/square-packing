module

public import SquarePacking.HypercubePacking.OneDeletion
public import SquarePacking.HypercubePacking.DimensionTransfer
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
public import SquarePacking.WastedSpace
public import SquarePacking.WastedSpace.BelowInteger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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

/-- The geometric one-deletion theorem supplies the integer offset as soon
as a uniform wasted-volume comparison is available. -/
theorem cStar_transfer_of_minimumWaste {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    (hw : ∀ x : ℝ, 1 ≤ x → C * minimumWaste 2 x ≤ minimumWaste d x)
    {k : ℕ} (hk : 2 ≤ k) : 1 + ⌊C / 2 * (cStar 2 k : ℝ)⌋₊ ≤ cStar d k := by
  let : NeZero d := ⟨by omega⟩
  rw [cStar_two (by omega : 0 < k)]
  exact cStar_transfer_of_waste_and_one_deletion hC (fun x hx => by
    simpa only [minimumWaste_two x (by linarith : 0 ≤ x)] using hw x hx)
    (fun _ => minimumSide_pow_sub_one hd) hk

/-- The wall estimates alone now suffice for the deletion comparison. -/
theorem cStar_transfer_of_local_wall_estimates {m : ℕ} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (wall : ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ) (P : Packing (m + 2) (Fin n) x)
      (r : Point m), r ∈ faceWindow m → Nonempty (LocalFaceEstimates P r L R)) :
    ∃ a > (0 : ℝ), ∀ k : ℕ, 2 ≤ k →
      1 + ⌊a * (cStar 2 k : ℝ)⌋₊ ≤ cStar (m + 2) k := by
  obtain ⟨C, hC, hw⟩ := waste_transfer_of_local_wall_estimates hL hR wall
  refine ⟨C / 2, by positivity, fun k hk => ?_⟩
  apply cStar_transfer_of_minimumWaste (by omega) hC _ hk
  intro x hx
  rw [minimumWaste_two x (by linarith)]
  exact hw x hx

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

/-- In every fixed dimension at least two, planar wasted area bounds wasted
volume from below, uniformly in the real side length. -/
theorem minimumWaste_transfer {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → C * minimumWaste 2 x ≤ minimumWaste d x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨L, hL, R, hR, H⟩ := exists_localFaceEstimates m
  obtain ⟨C, hC, h⟩ := waste_transfer_of_local_wall_estimates hL hR H
  exact ⟨C, hC, fun x hx => by rw [minimumWaste_two x (by linarith)]; exact h x hx⟩

/-- The coefficient in the waste comparison also compares the first numbers
of deletions permitting compression in the two dimensions. -/
theorem deficiency_transfer {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), (∀ x : ℝ, 1 ≤ x → C * minimumWaste 2 x ≤ minimumWaste d x) ∧
      ∀ k : ℕ, 2 ≤ k → C * (packingDeficiency 2 k : ℝ) ≤ (packingDeficiency d k : ℝ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := minimumWaste_transfer hd
  refine ⟨C, hC, h, fun k hk => ?_⟩
  have hk₀ : 0 < k := by omega
  rw [packingDeficiency_eq_cStar_add_one hk₀, packingDeficiency_eq_cStar_add_one hk₀,
    Nat.cast_add, Nat.cast_add, Nat.cast_one, cStar_two hk₀]
  exact deficiency_transfer_of_waste (fun x hx => by
    simpa only [minimumWaste_two x (by linarith : 0 ≤ x)] using h x hx) hk

/-- For each dimension, one positive coefficient transfers the planar deletion
threshold with an additive offset of one, at every integer side at least two. -/
theorem cStar_transfer {d : ℕ} (hd : 2 ≤ d) :
    ∃ a > (0 : ℝ), ∀ k : ℕ, 2 ≤ k → 1 + ⌊a * (cStar 2 k : ℝ)⌋₊ ≤ cStar d k := by
  obtain ⟨C, hC, h⟩ := minimumWaste_transfer hd
  exact ⟨C / 2, half_pos hC, fun _ => cStar_transfer_of_minimumWaste hd hC h⟩

open Filter

/-- The planar half-integer lower bound transfers to each fixed dimension. -/
theorem halfInteger_three_fifths {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      c * (k : ℝ) ^ (3 / 5 : ℝ) ≤ minimumWaste d ((k : ℝ) + 1 / 2) := by
  obtain ⟨C, hC, transfer⟩ := minimumWaste_transfer hd
  obtain ⟨b, hb, planar⟩ := WastedSpace.halfInteger_three_fifths
  refine ⟨C * b, mul_pos hC hb, fun k hk => ?_⟩
  have hx : 1 ≤ (k : ℝ) + 1 / 2 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have h := transfer _ hx
  rw [minimumWaste_two _ (by linarith)] at h
  exact (mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left (planar k) hC.le).trans h)

/-- Any eventual lower growth bound for the planar deletion threshold
transfers with a positive dimension-dependent factor. -/
theorem cStar_growth_transfer {d : ℕ} (hd : 2 ≤ d) {g : ℕ → ℝ}
    (H : ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop, b * g k ≤ (cStar 2 k : ℝ)) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * g k ≤ (cStar d k : ℝ) := by
  obtain ⟨a, ha, transfer⟩ := cStar_transfer hd
  obtain ⟨b, hb, planar⟩ := H
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  filter_upwards [eventually_ge_atTop 2, planar] with k hk hplanar
  have h : ⌊a * (cStar 2 k : ℝ)⌋₊ + 1 ≤ cStar d k := by
    simpa only [Nat.add_comm] using transfer k hk
  have hr : (⌊a * (cStar 2 k : ℝ)⌋₊ : ℝ) + 1 ≤ cStar d k := by exact_mod_cast h
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hplanar ha.le).trans
    ((Nat.lt_floor_add_one _).le.trans hr)

/-- The planar three-eighths lower bound on the deletion threshold transfers
to every fixed dimension. -/
theorem cStar_three_eighths {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (cStar d k : ℝ) := by
  apply cStar_growth_transfer hd
  obtain ⟨b, hb, h⟩ := Deficiency.cStar_three_eighths
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h] with k hk hplanar
  rwa [cStar_two (by omega)]

/-- Removing any fixed number of tiles still requires the integer side for
all sufficiently large grids of any fixed dimension. -/
theorem minimumSide_pow_sub_eventually {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, minimumSide d (k ^ d - j) = k := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, hb⟩ := cStar_three_eighths hd
  have hg : Tendsto (fun k : ℕ => c * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (j + 1), hg.eventually_ge_atTop (j : ℝ), hb] with k hk hj h
  apply (le_cStar_iff (by omega) ((show j ≤ k by omega).trans (Nat.le_pow (by omega : 0 < d)))).mp
  exact_mod_cast hj.trans h

/-- A fixed dimension has a uniform waste floor throughout each half-unit interval
immediately below a sufficiently large integer. -/
theorem minimumWaste_below_integer_three_eighths {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ minimumWaste d (k - δ) := by
  obtain ⟨C, hC, transfer⟩ := minimumWaste_transfer hd
  obtain ⟨b, hb, planar⟩ := WastedSpace.minimumWaste_below_integer_three_eighths
  refine ⟨C * b, mul_pos hC hb, ?_⟩
  filter_upwards [planar, eventually_ge_atTop 2] with k hk hk'
  intro δ hδ hhalf
  have hx : 1 ≤ (k : ℝ) - δ := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk']
  have h := transfer _ hx
  rw [minimumWaste_two _ (by linarith)] at h
  exact (mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left (hk δ hδ hhalf) hC.le).trans h)

end SquarePacking.HypercubePacking
