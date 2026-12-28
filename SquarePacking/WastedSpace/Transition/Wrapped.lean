module

public import SquarePacking.WastedSpace.Transition.Phase
public import SquarePacking.WastedSpace.Transition.Masks
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting unwrapped lines with a protected neighborhood -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

/-- Use the straight loss for the capped secant. The threshold one half
separates the two phases even when the board excess tends to zero. -/
def wrapped (J : ℝ → ℝ) := {x | 1 / 2 ≤ J x}

def unwrapped (J : ℝ → ℝ) (L : ℝ) := {x ∈ Icc 0 L | J x < 1 / 2}

open Classical in
def mask (J : ℝ → ℝ) (w x : ℝ) :=
  if (wrapped J).Nonempty then min 1 (max 0 (Metric.infDist x (wrapped J) / w - 1)) else 1

variable {w s L r : ℝ} {q : Point → ℝ}

theorem mask_regular (J : ℝ → ℝ) (pw : 0 < w) : Mask w⁻¹ (mask J w) := by
  classical
  by_cases h : (wrapped J).Nonempty
  · refine ⟨fun x => ?_, fun x y => ?_⟩
    · simp only [mask, ite_eq_left h]
      exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
    simp only [mask, ite_eq_left h]
    have cmp : |Metric.infDist x (wrapped J) - Metric.infDist y (wrapped J)| ≤ |x - y| := by
      simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt (wrapped J)).dist_le_mul x y
    apply (abs_min_sub_min_le_max ..).trans
    refine max_le (by rw [sub_self, abs_zero]; positivity) ((abs_max_sub_max_le_max ..).trans ?_)
    refine max_le (by rw [sub_self, abs_zero]; positivity) ?_
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos pw, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left cmp (by positivity)
  rw [show mask J w = fun _ => 1 by ext; simp [mask,h]]
  exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => by rw [sub_self, abs_zero]; positivity⟩

theorem mask_away (J : ℝ → ℝ) (pw : 0 < w) {x y : ℝ}
    (onMask : 0 < mask J w x) (near : |x - y| ≤ w) : J y < 1 / 2 := by
  classical
  by_contra! high
  have mem : y ∈ wrapped J := high
  have h : Metric.infDist x (wrapped J) / w ≤ 1 :=
    (div_le_one pw).mpr ((Metric.infDist_le_dist_of_mem mem).trans (by rwa [Real.dist_eq]))
  simp [mask, show (wrapped J).Nonempty from ⟨y,mem⟩, max_eq_left (sub_nonpos.mpr h)] at onMask

theorem continuous_loss (hq : ContDiff ℝ 1 q) (hs : s ≤ L) :
    Continuous (sectionLoss q s L) := by
  have H : Continuous (Function.uncurry (fun x t => q (x,t))) := hq.continuous
  have h := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun x t => q (x,t)) H (isCompact_Icc (a := s) (b := L))
  unfold sectionLoss
  simpa only [intervalIntegral.integral_of_le hs,
    integral_Icc_eq_integral_Ioc, Pi.neg_def] using h.neg

theorem unwrapped_loss (hu : r ≤ 1 / 4) {x : ℝ} (h : x < 1 / 2) :
    ENNReal.ofReal x ≤ 2 * defect r x := by
  apply le_trans (b := ENNReal.ofReal (2 * min x (1 - r - x)))
  · rcases le_total x (1 - r - x) with le | le
    · rw [min_eq_left le]
      by_cases neg : x ≤ 0
      · rw [ENNReal.ofReal_of_nonpos neg]; exact bot_le
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [min_eq_right le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact le_rfl

/-- Where the mask discards an unwrapped coordinate, either the phase
already has a large defect or the strip reaches a wrapped neighbor. -/
theorem mask_loss (hq : ContDiff ℝ 1 q) (s L : ℝ) (pw : 0 < w) (hu : r ≤ 1 / 4)
    (x : ℝ) (h : sectionLoss q s L x < 1 / 2) :
    let J := sectionLoss q s L
    ENNReal.ofReal (1 - mask J w x) ≤ 4 * (defect r (J x) + stripVariation q (2 * w) x) := by
  classical
  intro J
  have nn := ((mask_regular J pw).range x).1
  by_cases full : 1 ≤ mask J w x
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr full)]
    exact bot_le
  have le : ENNReal.ofReal (1 - mask J w x) ≤ 4 * ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  apply le.trans
  apply mul_le_mul_right
  by_cases big : 1 / 4 ≤ J x
  · apply le_add_right
    exact ENNReal.ofReal_le_ofReal (le_min big (by unfold J; linarith))
  have ne : (wrapped J).Nonempty := by
    by_contra empty
    simp [mask, empty] at full
  have near : Metric.infDist x (wrapped J) < 2 * w := by
    by_contra! far
    have le : 1 ≤ Metric.infDist x (wrapped J) / w - 1 :=
      by linarith only [(le_div_iff₀ pw).mpr far]
    exact full (by simp [mask, ne, le.trans (le_max_right 0 _)])
  obtain ⟨y, high, small⟩ := (Metric.infDist_lt_iff ne).mp near
  rw [Real.dist_eq, abs_sub_comm] at small
  have cmp := path_difference hq (z := fun _ => y) continuous_const (fun _ => small.le) s L
  apply le_add_left
  apply le_trans _ cmp
  apply ENNReal.ofReal_le_ofReal
  change 1 / 2 ≤ J y at high
  unfold J sectionLoss at high big
  exact le_trans (by linarith only [high,big]) (neg_le_abs _)

theorem measurable_unwrapped {J : ℝ → ℝ} (h : Continuous J) (L : ℝ) :
    MeasurableSet (unwrapped J L) := measurableSet_Icc.inter (measurableSet_lt h.measurable
      measurable_const)

theorem mask_mass (hq : ContDiff ℝ 1 q) (hs : s ≤ L) (pw : 0 < w) (hu : r ≤ 1 / 4)
    {B V : ℝ} (nb : 0 ≤ B) (nv : 0 ≤ V)
    (loss : (∫⁻ x in Icc 0 L, defect r (sectionLoss q s L x)) ≤ ENNReal.ofReal B)
    (variation : (∫⁻ x, stripVariation q (2 * w) x) ≤ ENNReal.ofReal V) :
    let J := sectionLoss q s L
    volume.real (unwrapped J L) ≤ (∫ x in Icc 0 L, mask J w x) + 4 * (B + V) := by
  intro J
  let S := unwrapped J L
  have sub : S ⊆ Icc 0 L := fun _ h => h.1
  have ms : MeasurableSet S := measurable_unwrapped (continuous_loss hq hs) _
  have fin := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sub (μ := volume))
  have m := mask_regular J pw
  have ia := (m.cont (by positivity)).integrableOn_Icc (μ := volume) (a := 0) (b := L)
  have fi : IntegrableOn (fun x => 1 - mask J w x) S :=
    (integrableOn_const fin).sub (ia.mono_set sub)
  have eq := ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fun x =>
    sub_nonneg.mpr (m.range x).2)
  have h : (∫⁻ x in S, ENNReal.ofReal (1 - mask J w x)) ≤
      ENNReal.ofReal (4 * (B + V)) := by
    apply (setLIntegral_mono' ms (fun x hx => mask_loss hq s L pw hu x hx.2)).trans
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _
      (measurable_stripVariation hq _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add nb nv]
    exact mul_le_mul_right (add_le_add ((lintegral_mono_set sub).trans loss)
      ((setLIntegral_le_lintegral S _).trans variation)) _
  rw [← eq, ENNReal.ofReal_le_ofReal_iff (by positivity),
    integral_sub (integrableOn_const fin) (ia.mono_set sub), setIntegral_const,
    smul_eq_mul, mul_one] at h
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add (setIntegral_mono_set ia
    (ae_of_all _ fun x => (m.range x).1) (ae_of_all _ sub)) le_rfl)

end SquarePacking.WastedSpace.Transition
