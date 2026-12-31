module

public import SquarePacking.SquareCovering.Rigidity.Current.Cutoff
public import SquarePacking.SquareCovering.Rigidity.Bands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distributing the variation of mesh angles over dyadic levels -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


/-- The linear ramp between two successive levels, with the lower angles kept. -/
def ramp (s x : ℝ) := 1 - (max 0 (x - s) - max 0 (x - 2 * s)) / s

variable {s x : ℝ}

theorem ramp_low (h : x ≤ s) (hs : 0 < s) : ramp s x = 1 := by
  simp [ramp, max_eq_left (sub_nonpos.mpr h),
    max_eq_left (show x - 2 * s ≤ 0 by linarith)]

theorem ramp_high (h : 2 * s ≤ x) (hs : 0 < s) : ramp s x = 0 := by
  rw [ramp, max_eq_right (show 0 ≤ x - s by linarith), max_eq_right (sub_nonneg.mpr h),
    show x - s - (x - 2 * s) = s by ring, div_self hs.ne', sub_self]

theorem ramp_range (hs : 0 < s) (x : ℝ) : ramp s x ∈ Icc (0 : ℝ) 1 := by
  rw [ramp, mem_Icc, sub_nonneg, div_le_iff₀ hs, sub_le_self_iff, le_div_iff₀ hs]
  grind

theorem ramp_lip (hs : 0 < s) (x y : ℝ) : |ramp s x - ramp s y| ≤ 1/s * |x-y| := by
  rw [ramp, ramp, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hs,
    one_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [abs_le, abs_eq_max_neg]
  grind

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f g : Point → ℝ}

/-- At a point, the interval of possible neighboring tilt values is
contained in [g − f, g + f]. Charge only its part above the level s. -/
def width (g f : Point → ℝ) (s : ℝ) (p : Point) :=
  max 0 (g p + f p - s) - max 0 (g p - f p - s)

def budget (g f : Point → ℝ) (s : ℝ) := ∫ p, width g f s p

private theorem width_bounds (mg : Measurable g) (i : Integrable f) (hf : ∀ p, 0 ≤ f p)
    (s : ℝ) : Integrable (width g f s) ∧ 0 ≤ budget g f s ∧ budget g f s ≤ 2 * ∫ p, f p := by
  have bd (p) : 0 ≤ width g f s p ∧ width g f s p ≤ 2 * f p := by
    have := hf p
    unfold width
    grind
  have m := mg.aestronglyMeasurable (μ := (volume : Measure Point))
  have b := i.aestronglyMeasurable
  have meas : AEStronglyMeasurable (width g f s) :=
    (aestronglyMeasurable_const.sup ((m.add b).sub aestronglyMeasurable_const)).sub
      (aestronglyMeasurable_const.sup ((m.sub b).sub aestronglyMeasurable_const))
  refine ⟨(i.const_mul 2).mono' meas (ae_of_all _ fun p => ?_),
    integral_nonneg fun p => (bd p).1, ?_⟩
  · rw [Real.norm_of_nonneg (bd p).1]; exact (bd p).2
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun p => (bd p).1) (i.const_mul 2)
      (ae_of_all _ fun p => (bd p).2)

private theorem nearby (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    {w : Point} (hw : ‖w‖ ≤ 1) (p : Point) :
    |meshTilt t L (p-w) - meshTilt t L p| ≤ f p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hw
  have close (x u : ℝ) (a : |u| ≤ 1) : |(⌊x-u⌋ : ℝ) + 1/2 - x| ≤ 3/2 :=
    abs_le.mpr (by constructor <;>
      linarith [Int.floor_le (x-u), Int.lt_floor_add_one (x-u), (abs_le.mp a).1, (abs_le.mp a).2])
  have v : pixel (⌊(p-w).1⌋, ⌊(p-w).2⌋) ∈ disk p 4 := near_disk (by
    simp only [pixel, Prod.fst_sub, Prod.snd_sub]
    linarith only [close p.1 _ hw.1, close p.2 _ hw.2])
  let q (z : Point) : UnitSquare := ⟨z, sample t L z⟩
  have eq (z) : meshTilt t L z = (q z).inclination := (q z).inclination_eq_orientationDist.symm
  rw [eq, eq]
  exact (abs_inclination_sub_le _ _).trans
    (h.compare v (pixel_near p) (c.label hl _) (c.label hl _))

theorem level_budget (h : Control t L f) (s : ℝ) :
    0 ≤ budget (meshTilt t L) f s ∧ budget (meshTilt t L) f s ≤ 2 * ∫ p, f p :=
  (width_bounds (measurable_meshTilt ..) h.integrable h.nonneg s).2

theorem level_moves (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L)) (hs : 0 < s) :
    let g := meshTilt t L
    let V := budget g f s - budget g f (2 * s)
    0 ≤ V ∧ Moves (ramp s ∘ g) (V/s) := by
  intro g V
  have mg : Measurable g := measurable_meshTilt ..
  have hi (a) := (width_bounds mg h.integrable h.nonneg a).1
  have mv : Measurable (ramp s ∘ g) := by unfold ramp; fun_prop
  have e : (∫ p, (width g f s p - width g f (2 * s) p) / s) = V / s := by
    rw [integral_div, integral_sub (hi _) (hi _)]
    rfl
  constructor
  · unfold V budget
    apply sub_nonneg.mpr
    apply integral_mono (hi _) (hi _)
    intro p
    have := h.nonneg p
    unfold width
    grind
  apply moves_of_unit
  intro w hw
  apply Cost.of_le ((mv.comp (measurable_id.sub measurable_const)).sub mv).aestronglyMeasurable
    (((hi s).sub (hi (2 * s))).div_const s) _ e.le
  apply ae_of_all
  intro p
  change ‖ramp s (g (p-w)) - ramp s (g p)‖ ≤ (width g f s p - width g f (2 * s) p)/s
  rw [Real.norm_eq_abs, ramp, ramp, sub_sub_sub_cancel_left, ← sub_div,
    abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  have ne : |g (p-w) - g p| ≤ f p := nearby h hl c hw p
  rw [abs_le] at ne ⊢
  unfold width
  grind (splits := 20)

end SquarePacking.SquareCovering.Profile
