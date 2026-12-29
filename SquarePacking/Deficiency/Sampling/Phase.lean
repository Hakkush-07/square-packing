module

public import SquarePacking.Deficiency.Ordered
public import SquarePacking.Deficiency.Sampling.Selection
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Periodic tests of an arc away from zero

The two ramps have width ε/2. Stopping at 1 − ε prevents a small
nonnegative primitive from reaching the arc by wrapping backwards.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.Sampling

def depth (t ε x : ℝ) :=
  max (min (Int.fract x - t) (1 - ε - Int.fract x)) 0

def ramp (t ε x : ℝ) := min 1 (2 / ε * depth t ε x)

variable {t ε : ℝ}

private theorem depth_step (ht : 0 ≤ t) (pe : 0 < ε) (x y : ℝ) :
    depth t ε x ≤ depth t ε y + |x - y| := by
  have dy : 0 ≤ depth t ε y := le_max_right _ _
  refine max_le ?_ (add_nonneg dy (abs_nonneg _))
  rcases lt_trichotomy ⌊x⌋ ⌊y⌋ with h | h | h
  · have e : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast (show ⌊x⌋ + 1 ≤ ⌊y⌋ from h)
    refine (min_le_right _ _).trans ?_
    rw [Int.fract]
    linarith only [pe, dy, e, Int.floor_le y, neg_le_abs (x - y)]
  · unfold depth
    refine le_trans ?_ (add_le_add (le_max_left _ 0) le_rfl)
    rw [min_add, Int.fract, Int.fract, h]
    exact min_le_min (by linarith [le_abs_self (x - y)]) (by linarith [neg_le_abs (x - y)])
  · have e : (⌊y⌋ : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast (show ⌊y⌋ + 1 ≤ ⌊x⌋ from h)
    refine (min_le_left _ _).trans ?_
    rw [Int.fract]
    linarith only [ht, dy, e, Int.lt_floor_add_one y, le_abs_self (x - y)]

theorem ramp_test (ht : 0 ≤ t) (pe : 0 < ε) : Ordered.Test (ramp t ε) 1 (2 / ε) := by
  have nk : 0 ≤ 2 / ε := by positivity
  have one (x y : ℝ) : ramp t ε x ≤ ramp t ε y + 2 / ε * |x - y| := by
    have step := mul_le_mul_of_nonneg_left (depth_step ht pe x y) nk
    rw [mul_add] at step
    rw [ramp, ramp, min_add]
    exact min_le_min (le_add_of_nonneg_right (mul_nonneg nk (abs_nonneg _))) step
  refine ⟨fun x => ?_, fun x => le_min zero_le_one (mul_nonneg nk (le_max_right _ _)),
    fun x => min_le_left _ _, fun x y => abs_le.mpr ?_⟩
  · simp only [ramp, depth, Int.fract_add_one]
  · have back := one y x
    rw [abs_sub_comm y x] at back
    constructor <;> linarith only [one x y, back]

theorem ramp_mean (ht : 0 ≤ t) (pe : 0 < ε) :
    1 - t - 2 * ε ≤ ∫ z in (0 : ℝ)..1, ramp t ε z := by
  let l := t + ε / 2
  let r := 1 - ε - ε / 2
  have sub : Icc l r ⊆ Icc (0 : ℝ) 1 := by
    rintro z ⟨hl, hr⟩
    unfold l at hl
    unfold r at hr
    exact ⟨by linarith, by linarith⟩
  have flat : EqOn (ramp t ε) (fun _ => 1) (Icc l r) := by
    rintro z ⟨hl, hr⟩
    unfold l at hl
    unfold r at hr
    have hz := Int.fract_eq_self.mpr (show 0 ≤ z ∧ z < 1 from ⟨by linarith, by linarith⟩)
    rw [ramp, depth, hz, min_eq_left]
    rw [div_mul_eq_mul_div, le_div_iff₀ pe]
    have lo : ε / 2 ≤ max (min (z - t) (1 - ε - z)) 0 :=
      le_max_of_le_left (le_min (by linarith) (by linarith))
    linarith
  have test := ramp_test ht pe
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine le_trans ?_ (setIntegral_mono_set test.continuous.integrableOn_Icc
    (ae_of_all _ test.nonneg) (Filter.Eventually.of_forall fun _ => @sub _))
  rw [setIntegral_congr_fun measurableSet_Icc flat, setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul, mul_one]
  exact le_max_of_le_left (by unfold l r; linarith)

/-- The physical transfer from the weighted covering to (O20) is the
only input here. Both sides can use the same error and coefficient. -/
def Coverage {X : Type*} [MeasurableSpace X] (μ : Measure X) (θ : X → ℝ)
    (ε ρ p : ℝ) : Prop :=
  ∀ h : ℝ → ℝ, Ordered.Test h 1 (2 / ε) →
    (∫ z in (0 : ℝ)..1, h z) ≤ ρ + p * ∫ x, h (θ x) ∂μ

theorem Coverage.arcTests {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {θ : X → ℝ} {ρ p : ℝ} (cover : Coverage μ θ ε ρ p) (mθ : Measurable θ)
    (pe : 0 < ε) (np : 0 ≤ p) : ArcTests μ θ ε ρ p := by
  intro t ht
  let s := {x | t < Int.fract (θ x) ∧ Int.fract (θ x) < 1 - ε}
  have ms : MeasurableSet s := (measurableSet_lt measurable_const mθ.fract).inter
    (measurableSet_lt mθ.fract measurable_const)
  have test := ramp_test ht.1 pe
  have point (x : X) : ramp t ε (θ x) ≤ s.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact test.bounded _
    rw [indicator_of_notMem hx]
    have outside : min (Int.fract (θ x) - t) (1 - ε - Int.fract (θ x)) ≤ 0 := by
      by_contra! h
      obtain ⟨a, b⟩ := lt_min_iff.mp h
      exact hx ⟨by linarith, by linarith⟩
    rw [ramp, depth, max_eq_right outside, mul_zero]
    exact min_le_right _ _
  refine (ramp_mean ht.1 pe).trans ((cover _ test).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ np)))
  rw [← integral_indicator_one ms]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => test.nonneg (θ x))
    ((integrable_const _).indicator ms) (ae_of_all _ point)

end SquarePacking.Deficiency.Sampling
