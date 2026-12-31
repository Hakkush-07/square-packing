module

public import SquarePacking.SquareCovering.Rigidity.Current.Carrier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averages in section coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {m : ℕ} {d : TransportDirection}

/-- In section coordinates the kernel acts on center minus sample. -/
def profile (d : TransportDirection) (m : ℕ) (p : Point) :=
  kernel m 0 (d.physical (-p))

theorem profile_at (d : TransportDirection) (m : ℕ) (z p : Point) :
    profile d m (z - p) = kernel m (d.physical z) (d.physical p) := by
  simp [profile, kernel]

theorem profile_nonneg (d : TransportDirection) (m : ℕ) (p : Point) :
    0 ≤ profile d m p := kernel_nonneg ..

theorem profile_smooth_two (d : TransportDirection) (m : ℕ) : ContDiff ℝ 2 (profile d m) := by
  have e : ContDiff ℝ 2 (fun p : Point => (m : ℝ)⁻¹ • (d.physical (-p) - 0)) :=
    (d.physical.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_id.neg |>.sub contDiff_const).const_smul _
  exact contDiff_const.mul ((base_smooth.of_le (by simp)).comp e)

theorem profile_smooth (d : TransportDirection) (m : ℕ) : ContDiff ℝ 1 (profile d m) :=
  (profile_smooth_two d m).of_le (by norm_num)

theorem profile_compact (d : TransportDirection) (hm : 0 < (m : ℝ)) :
    HasCompactSupport (profile d m) := by
  have e := (hasCompactSupport_rescaleField ((m : ℝ)⁻¹ ^ 2)
    (by positivity : 0 < (m : ℝ)⁻¹) base_compact).comp_homeomorph
      ((Homeomorph.neg Point).trans d.physical.toHomeomorph)
  unfold profile kernel
  simp only [sub_zero]
  exact e

theorem profile_support (d : TransportDirection) (hm : 0 < (m : ℝ)) {z p : Point}
    (h : profile d m (z - p) ≠ 0) :
    |p.1 - z.1| ≤ m / 2 ∧ |p.2 - z.2| ≤ m / 2 := by
  rw [profile_at] at h
  have b := Metric.mem_closedBall.mp (kernel_support hm (d.physical z)
    (subset_tsupport _ (show (kernel m (d.physical z) (d.physical p) : ℂ) ≠ 0 by
      exact_mod_cast h)))
  rwa [d.physical.isometry.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at b

theorem physical_preserves (d : TransportDirection) :
    MeasurePreserving d.physical (volume : Measure Point) volume := by
  cases d with
  | vertical => exact MeasurePreserving.id _
  | horizontal => rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap

theorem physical_emb (d : TransportDirection) : MeasurableEmbedding d.physical :=
  d.physical.toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem profile_mass (d : TransportDirection) (hm : 0 < (m : ℝ)) (z : Point) :
    (∫ p, profile d m (z - p)) = 1 := by
  simp_rw [profile_at]
  rw [(physical_preserves d).integral_comp (physical_emb d), kernel_mass hm]

theorem profile_integrable (d : TransportDirection) (hm : 0 < (m : ℝ)) (z : Point) :
    Integrable (fun p => profile d m (z - p)) := by
  simp_rw [profile_at]
  exact (physical_preserves d).integrable_comp_of_integrable (kernel_integrable hm _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point → E} {A : ℝ}

def smooth (d : TransportDirection) (m : ℕ) (u : Point → E) (z : Point) :=
  ∫ p, profile d m (z - p) • u p

omit [NormedSpace ℝ E] in
theorem local_of_bound [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (mu : Measurable u) (b : ∀ p, ‖u p‖ ≤ A) :
    LocallyIntegrable u := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  exact IntegrableOn.of_bound hk.measure_lt_top mu.aestronglyMeasurable A (ae_of_all _ b)

theorem smooth_regular (d : TransportDirection) (hm : 0 < (m : ℝ)) (hi : LocallyIntegrable u) :
    ContDiff ℝ 1 (smooth d m u) :=
  (profile_compact d hm).contDiff_convolution_right
    (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip hi (profile_smooth d m)

theorem smooth_le (d : TransportDirection) (hm : 0 < (m : ℝ))
    (b : ∀ p, ‖u p‖ ≤ A) (z : Point) : ‖smooth d m u z‖ ≤ A := by
  have eq : (∫ p, profile d m (z - p) * A) = A := by
    rw [integral_mul_const, profile_mass d hm, one_mul]
  apply le_trans _ eq.le
  apply norm_integral_le_of_norm_le ((profile_integrable d hm z).mul_const _)
  apply ae_of_all
  intro p
  rw [norm_smul, Real.norm_of_nonneg (profile_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (b p) (profile_nonneg ..)

theorem smooth_constant [CompleteSpace E] (d : TransportDirection) (hm : 0 < (m : ℝ))
    {z : Point} {a : E}
    (h : ∀ p, profile d m (z - p) ≠ 0 → u p = a) :
    smooth d m u z = a := by
  have e (p : Point) : profile d m (z - p) • u p = profile d m (z - p) • a := by
    by_cases hp : profile d m (z - p) = 0
    · simp [hp]
    rw [h p hp]
  simp_rw [smooth, e, integral_smul_const, profile_mass d hm, one_smul]

end Current

end Rigidity

end SquarePacking.SquareCovering
