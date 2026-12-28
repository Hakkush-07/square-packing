module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalPrimitive
public import SquarePacking.WastedSpace.SharpWaste.DiagonalTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two one-dimensional tests at diagonal frequency

Keep the derivatives evaluated at the original spatial coordinates.
The same identity works on each parallel tile and on the whole test box.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

def diagonalWeight (a b : ℝ → ℂ) (p : Point) : ℂ :=
  testWeight a p.1 * testWeight b p.2

def weightedMode (a b : ℝ → ℂ) (p : Point) : ℂ :=
  diagonalWeight a b p * planeMode 1 1 p

/-- Test two phases relative to the background. The values may depend
on both coordinates, or be constant on a whole tile. -/
def phaseTest (a b : ℝ → ℂ) (p : Point) (F G : ℂ) : ℂ :=
  a p.1 * (F - gridPhase p.1) * (b p.2 * (G - gridPhase p.2))

theorem phaseTest_separable (a b : ℝ → ℂ) (F G : ℂ) (I J : Set ℝ) :
    (∫ p in I ×ˢ J, phaseTest a b p F G) =
      (∫ x in I, a x * (F - gridPhase x)) * ∫ y in J, b y * (G - gridPhase y) := by
  rw [Measure.volume_eq_prod]
  exact setIntegral_prod_mul (fun x => a x * (F - gridPhase x))
    (fun y => b y * (G - gridPhase y)) I J

theorem weightedMode_separable (a b : ℝ → ℂ) (I J : Set ℝ) :
    (∫ p in I ×ˢ J, weightedMode a b p) =
      (∫ x in I, testWeight a x * gridPhase x) * ∫ y in J, testWeight b y * gridPhase y := by
  have eq : weightedMode a b = fun p => testWeight a p.1 * gridPhase p.1 *
      (testWeight b p.2 * gridPhase p.2) := by
    funext p
    simp only [weightedMode, diagonalWeight, planeMode, mode, Int.cast_one, one_mul]
    ring
  rw [eq, Measure.volume_eq_prod]
  exact setIntegral_prod_mul (fun x => testWeight a x * gridPhase x)
    (fun y => testWeight b y * gridPhase y) I J

variable {R e : ℝ} {a b : ℝ → ℂ}

theorem parallel_diagonal_identity (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (q : UnitSquare) :
    (∫ p in parallelBox q, phaseTest a b p (gridPhase (q.center.1 - 1 / 2))
      (gridPhase (q.center.2 - 1 / 2))) = ∫ p in parallelBox q, weightedMode a b p := by
  rw [parallelBox, box, phaseTest_separable, ha.unit_identity, hb.unit_identity,
    weightedMode_separable]

theorem box_diagonal_identity (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (hr : 0 ≤ R) :
    (∫ p in box 0 R, phaseTest a b p (gridPhase R) (gridPhase R)) =
      ∫ p in box 0 R, weightedMode a b p := by
  rw [centered_box, phaseTest_separable, weightedMode_separable]
  unfold spanI
  rw [ha.primitive_identity (neg_le_self hr) (Or.inl (ha.primitive_left le_rfl)),
    hb.primitive_identity (neg_le_self hr) (Or.inl (hb.primitive_left le_rfl))]

theorem continuous_diagonalWeight (ha : DiagonalTest R e a) (hb : DiagonalTest R e b) :
    Continuous (diagonalWeight a b) :=
  (continuous_const.mul (ha.continuous_primitive.comp continuous_fst)).mul
    (continuous_const.mul (hb.continuous_primitive.comp continuous_snd))

theorem weightedMode_outside (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    {p : Point} (hp : p ∉ box 0 R) : weightedMode a b p = 0 := by
  rw [centered_box, mem_prod, not_and_or] at hp
  rcases hp with hp | hp
  · simp [weightedMode, diagonalWeight, testWeight, ha.primitive_outside hp]
  · simp [weightedMode, diagonalWeight, testWeight, hb.primitive_outside hp]

/-- For R = 3M/e the bound depends only on M. -/
def weightBound (R e : ℝ) : ℝ := ‖frequency 1‖ * (2 * R * e + 1)

theorem weightBound_nonneg (hr : 0 ≤ R) (he : 0 ≤ e) : 0 ≤ weightBound R e := by
  unfold weightBound
  positivity

theorem DiagonalTest.norm_weight (ha : DiagonalTest R e a) (hr : 0 ≤ R) (x : ℝ) :
    ‖testWeight a x‖ ≤ weightBound R e := by
  rw [testWeight, norm_mul]
  exact mul_le_mul_of_nonneg_left ((ha.norm_primitive hr x).trans
    (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)

theorem norm_diagonalWeight (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (hr : 0 ≤ R) (p : Point) :
    ‖diagonalWeight a b p‖ ≤ weightBound R e ^ 2 := by
  rw [diagonalWeight, norm_mul, sq]
  exact mul_le_mul (ha.norm_weight hr _) (hb.norm_weight hr _) (norm_nonneg _)
    ((norm_nonneg _).trans (ha.norm_weight hr p.1))

theorem diagonalWeight_diff (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (hr : 0 ≤ R) (he : 0 ≤ e) {p z : Point} (hp : p ∈ box z 1) :
    ‖diagonalWeight a b p - diagonalWeight a b z‖ ≤ 2 * weightBound R e ^ 2 * e := by
  let H := weightBound R e
  have nn : 0 ≤ H := weightBound_nonneg hr he
  have step {f} (hf : DiagonalTest R e f) {x y : ℝ} (xy : |x - y| ≤ 1) :
      ‖testWeight f x - testWeight f y‖ ≤ H * e := by
    rw [testWeight, testWeight, ← mul_sub, norm_mul]
    apply mul_le_mul _ ((hf.primitive_diff ..).trans (mul_le_of_le_one_right he xy))
      (norm_nonneg _) nn
    exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (by positivity))
  obtain ⟨u,v⟩ := mem_box_iff.mp hp
  rw [diagonalWeight, diagonalWeight, show ∀ x y z t : ℂ,
    x * y - z * t = (x - z) * y + z * (y - t) from fun _ _ _ _ => by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul (step ha u) (hb.norm_weight hr _) (norm_nonneg _)
    (mul_nonneg nn he)) (mul_le_mul (ha.norm_weight hr _) (step hb v) (norm_nonneg _) nn)).trans_eq
      (by unfold H; ring)

end SquarePacking.WastedSpace.SharpWaste
