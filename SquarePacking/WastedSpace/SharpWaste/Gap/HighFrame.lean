module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameMean
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlatShift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common signed tilt and its half-period in physical coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

def highFrame (γ : ℝ) : UnitSquare := ⟨0, γ⟩

def halfHeight (γ : ℝ) := |1 / (2 * sin γ)|

def frameStep (γ : ℝ) : Point := (-halfHeight γ * sin γ, halfHeight γ * cos γ)

def unturn (γ : ℝ) (z : Point) := (highFrame γ).verticalLine z.1 z.2

theorem unturn_coord (γ : ℝ) (p : Point) : unturn γ ((highFrame γ).coord p) = p :=
  (highFrame γ).verticalLine_coord p

theorem coord_unturn (γ : ℝ) (z : Point) : (highFrame γ).coord (unturn γ z) = z :=
  (highFrame γ).coord_verticalLine z.1 z.2

theorem unturn_measurable (γ : ℝ) : Measurable (unturn γ) := by
  unfold unturn UnitSquare.verticalLine
  fun_prop

theorem unturn_volume (γ : ℝ) (S : Set Point) :
    volume (unturn γ ⁻¹' S) = volume S := by
  let F := highFrame γ
  have emb := F.continuous_coord.measurable.measurableEmbedding F.coord_injective
  rw [← F.measurePreserving_coord.measure_preimage_emb emb (unturn γ ⁻¹' S),
    preimage_preimage]
  have eq : (fun x => unturn γ (F.coord x)) = id := funext (unturn_coord γ)
  rw [eq,preimage_id]

theorem unturn_shift {j k γ : ℝ} (len : k - j = halfHeight γ) (x : ℝ) :
    unturn γ (x, k) = unturn γ (x, j) + frameStep γ := by
  rw [show k = j + halfHeight γ by linarith]
  ext <;> simp only [unturn,UnitSquare.verticalLine,highFrame,frameStep,Prod.fst_add,
    Prod.snd_add] <;> ring

theorem frameStep_small {γ r : ℝ} (h : halfHeight γ ≤ r) : frameStep γ ∈ box 0 r := by
  simp only [mem_box_iff,Prod.fst_zero,Prod.snd_zero,sub_zero,frameStep,abs_mul,abs_neg]
  have n : 0 ≤ halfHeight γ := abs_nonneg _
  rw [abs_of_nonneg n]
  exact ⟨(mul_le_of_le_one_right n (abs_sin_le_one _)).trans h,
    (mul_le_of_le_one_right n (abs_cos_le_one _)).trans h⟩

theorem halfHeight_bounds {γ : ℝ} (pos : 0 < |γ|) (small : |γ| ≤ 1 / 20) :
    sin γ ≠ 0 ∧ 10 ≤ halfHeight γ ∧ |γ| * halfHeight γ ≤ 1 := by
  have lo : 1 / 2 * |γ| ≤ |sin γ| := by
    apply le_trans _ (mul_abs_le_abs_sin (show |γ| ≤ π / 2 by linarith [pi_gt_three]))
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])) pos.le
  have ps : 0 < |sin γ| := by linarith
  have eq : halfHeight γ = 1 / (2 * |sin γ|) := by
    unfold halfHeight
    rw [abs_div,abs_mul,abs_one,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [eq]
  refine ⟨abs_pos.mp ps,(le_div_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith [abs_sin_le_abs (x := γ)]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

/-- The frame change preserves separation on the orientation circle,
including when two tiles use different quarter-turn representatives. -/
theorem relative_distance (γ : ℝ) (Q U : UnitSquare) :
    orientationDist (relativeTile (highFrame γ) Q).angle (relativeTile (highFrame γ) U).angle =
      orientationDist Q.angle U.angle := by
  simp only [relativeTile,highFrame,orientationDist,sub_eq_add_neg,orientation_add,
    UnitSquare.orientation_signedAngle,dist_add_right]

variable {ι : Type*} {tile : ι → UnitSquare} {H : Finset ι} {γ : ℝ}

theorem high_separation (high : ∀ i ∈ H, (tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (tile i).inclination ≤ |γ| / 2) :
    ∀ i ∈ H, ∀ j ∉ H, |γ| / 2 ≤ orientationDist (relativeTile (highFrame γ) (tile i)).angle
      (relativeTile (highFrame γ) (tile j)).angle := by
  intro i hi j hj
  rw [relative_distance]
  apply le_trans _ (abs_inclination_sub_le ..)
  have eq : (tile i).inclination = |γ| := by rw [← UnitSquare.abs_signedAngle,high i hi]
  exact le_trans (by linarith [low j hj]) (le_abs_self _)

theorem low_relative (low : ∀ i ∉ H, (tile i).inclination ≤ |γ| / 2) :
    ∀ i ∉ H, |(relativeTile (highFrame γ) (tile i)).angle| ≤ 2 * |γ| := by
  intro i hi
  change |(tile i).signedAngle - γ| ≤ _
  exact (abs_sub ..).trans (by rw [UnitSquare.abs_signedAngle]; linarith [low i hi,abs_nonneg γ])

end SquarePacking.WastedSpace.SharpWaste.Gap
