module

public import SquarePacking.WastedSpace.SharpWaste.Straightening
public import SquarePacking.WastedSpace.UniformWaste
public import SquarePacking.WastedSpace.GridThreshold.PhasePrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The integer selected by the exit phase

The rate of the lift is nonpositive. A small exit error therefore places
the sum of the fractional side and the accumulated loss near a *positive*
integer. The cap by `r` records exactly when this inference is available.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Mass on a full straight line in section coordinates. -/
def lineMass (d : TransportDirection) (w : Point → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, w (d.physical (x, t))

theorem measurable_lineMass (d : TransportDirection) {w : Point → ℝ≥0∞} (hw : Measurable w) :
    Measurable (lineMass d w) :=
  (hw.comp d.physical.continuous.measurable).lintegral_prod_right'

theorem lintegral_lineMass (d : TransportDirection) {w : Point → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, lineMass d w x) = ∫⁻ p, w p := by
  rw [← d.lintegral_physical w, Measure.volume_eq_prod]
  exact (lintegral_prod (fun p : Point => w (d.physical p))
    (hw.comp d.physical.continuous.measurable).aemeasurable).symm

/-- Shortfall from the target `1 - r`, capped by the distance from the incoming integer. -/
def shortfall (r : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  min (ENNReal.ofReal r) (ENNReal.ofReal (1 - r) - m)

/-- If the lift has decreased, the exit chord controls the shortfall, even for
a fractional side arbitrarily close to zero. -/
theorem shortfall_le_chord (k : ℕ) (r : ℝ) {v : ℝ} (hv : v ≤ 0) :
    shortfall r (ENNReal.ofReal (-v)) ≤ ‖gridPhase (k + r) - gridPhase v‖ₑ := by
  let t := k + r - v
  have eq : ‖gridPhase (k + r) - gridPhase v‖ = boundaryPhaseDefect t := by
    have h := gridPhase_add t v
    rw [show t + v = k + r by dsimp [t]; ring] at h
    rw [h, ← sub_one_mul, norm_mul, norm_gridPhase, mul_one, boundaryPhaseDefect]
  rw [← ofReal_norm, eq]
  have dist : |t - (round t : ℝ)| ≤ boundaryPhaseDefect t :=
    (show integerDistance t ≤ 4 * integerDistance t by
      linarith [show 0 ≤ integerDistance t from abs_nonneg _]).trans
        (boundaryPhaseDefect_bounds t).1
  obtain ⟨lo, hi⟩ := abs_le.mp dist
  rcases le_or_gt (round t) (k : ℤ) with h | h
  · have h' : (round t : ℝ) ≤ k := by exact_mod_cast h
    apply min_le_of_left_le
    exact ENNReal.ofReal_le_ofReal (by dsimp only [t] at *; linarith)
  · have h' : (k : ℝ) + 1 ≤ (round t : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    apply min_le_of_right_le
    rw [tsub_le_iff_right, ← ENNReal.ofReal_add
      (show 0 ≤ boundaryPhaseDefect t from norm_nonneg _) (neg_nonneg.mpr hv)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [t] at *; linarith)

/-- Changing the measured loss by at most `e` in the downward direction
can increase its shortfall by at most `e`. -/
theorem shortfall_transfer {a b e : ℝ≥0∞} (h : a ≤ b + e) (r : ℝ) :
    shortfall r b ≤ shortfall r a + e := by
  unfold shortfall
  rw [← min_add_add_right]
  refine le_min ((min_le_left ..).trans le_self_add) ((min_le_right ..).trans ?_)
  rw [tsub_le_iff_right, add_assoc, add_comm e]
  exact (le_tsub_add ..).trans (add_le_add le_rfl h)

/-- Smoothed excess secant accumulated on the straight line. -/
def lineLoss {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection) (τ : ℝ) : ℝ → ℝ≥0∞ :=
  lineMass d (fun p => ENNReal.ofReal (gridPhaseSpeed tile τ p))

/-- The transported loss is nonnegative and controlled by its straight section. -/
theorem exit_lift {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (d : TransportDirection) {τ s D r : ℝ} (ht : 0 ≤ τ) (k : ℕ) (hs : s ≤ k + r)
    {v : Point → ℝ} (F : TransverseFlow v s) (x : ℝ)
    (disp : ∀ t, |F.position t (F.label (x, k + r)) - x| ≤ D) :
    let q := gridPhaseRate d tile τ
    let V := F.predictedLift q (x, k + r)
    V ≤ 0 ∧ ENNReal.ofReal (-V) ≤ lineLoss tile d τ x + stripVariation q D x := by
  intro q
  let L := (k : ℝ) + r
  let z (t : ℝ) := F.position t (F.label (x, L))
  let V := F.predictedLift q (x, L)
  let U := ∫ t in s..L, q (x, t)
  have hq : ContDiff ℝ 1 q := (contDiff_gridPhaseRate d tile hd ht).of_le (by simp)
  have hn (p : Point) : q p ≤ 0 := neg_nonpos.mpr (gridPhaseSpeed_mem tile hd ht _).1
  have hv : V ≤ 0 := by
    change (∫ t in s..L, q (z t, t)) ≤ 0
    rw [intervalIntegral.integral_of_le hs]
    exact integral_nonpos fun _ => hn _
  have hu : ENNReal.ofReal |U| ≤ lineLoss tile d τ x := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    unfold U
    rw [intervalIntegral.integral_of_le hs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    apply lintegral_mono
    intro t
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (hn _)]
    simp only [q, gridPhaseRate, neg_neg, le_refl]
  have cmp : ENNReal.ofReal |V - U| ≤ stripVariation q D x :=
    path_difference hq (F.continuous_trajectory _) disp s L
  have h : ENNReal.ofReal (-V) ≤ lineLoss tile d τ x + stripVariation q D x := by
    refine le_trans ?_ (add_le_add hu cmp)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs U, neg_le_abs (V - U)])
  exact ⟨hv,h⟩

/-- Pointwise comparison for a trajectory through the exit at `x`. -/
theorem exit_comparison {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (d : TransportDirection) {τ s D r : ℝ} (ht : 0 ≤ τ) (k : ℕ) (hs : s ≤ k + r)
    {v : Point → ℝ} (F : TransverseFlow v s) (x : ℝ)
    (disp : ∀ t, |F.position t (F.label (x, k + r)) - x| ≤ D) :
    let q := gridPhaseRate d tile τ
    shortfall r (lineLoss tile d τ x) ≤
      ‖gridPhase (k + r) - gridPhase (F.predictedLift q (x, k + r))‖ₑ + stripVariation q D x := by
  obtain ⟨hv,h⟩ := exit_lift tile hd d ht k hs F x disp
  exact (shortfall_transfer h r).trans (add_le_add (shortfall_le_chord k r hv) le_rfl)

end SquarePacking.WastedSpace.SharpWaste
