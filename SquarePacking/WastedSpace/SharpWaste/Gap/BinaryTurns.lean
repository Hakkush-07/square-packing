module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AnchorFees
public import SquarePacking.WastedSpace.SharpWaste.Gap.UnionFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Replacing actual high occupation by one step of the measured history -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

open Real ThreeAngles

variable {n : ℕ} {L γ σ : ℝ} {P : Packing (Fin n) L L}

theorem binary_turns (hl : 0 ≤ L) (ps : 0 < σ) (cap : σ ≤ π / 8)
    (F : TransverseFlow v s) (γ y a b u : ℝ)
    (inside : ∀ t ∈ uIoc a b, F.sectionPath y t ∈ rect L L) :
    ENNReal.ofReal |flightTurns F (binarySource P γ σ) y a b -
      (flightTurns F (phaseSource P γ σ) y a b + (1 - cos γ) * ((b - a) * u))| ≤
      ENNReal.ofReal (1 - cos γ) *
        ∫⁻ t in uIoc a b, bitError P .vertical |γ| u (F.sectionPath y t) := by
  let q := fun t => phaseSource P γ σ (F.sectionPath y t)
  let h := fun t => high P .vertical |γ| (F.sectionPath y t)
  have iq : IntervalIntegrable q volume a b :=
    ((phase_source_regular hl ps cap).continuous.comp
      (F.continuous_sectionPath y)).intervalIntegrable a b
  have ih : IntervalIntegrable h volume a b := by
    apply bounded_interval ((high_measurable ..).comp (F.continuous_sectionPath y).measurable)
    intro t
    rw [Function.comp_apply,high,highBit]
    split <;> norm_num
  have eq : flightTurns F (binarySource P γ σ) y a b -
      (flightTurns F (phaseSource P γ σ) y a b + (1 - cos γ) * ((b - a) * u)) =
      (1 - cos γ) * (∫ t in a..b, h t - u) := by
    change (∫ t in a..b, q t + (1 - cos γ) * h t) -
      ((∫ t in a..b, q t) + (1 - cos γ) * ((b - a) * u)) = _
    rw [intervalIntegral.integral_add iq (ih.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ih intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have nt := sub_nonneg.mpr (cos_le_one γ)
  rw [eq,abs_mul,abs_of_nonneg nt,ENNReal.ofReal_mul nt]
  apply mul_le_mul_right
  rw [← Real.norm_eq_abs,intervalIntegral.norm_integral_eq_norm_integral_uIoc,ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply setLIntegral_mono' measurableSet_uIoc
  intro t ht
  rw [bitError,indicator_of_mem (inside t ht),← ofReal_norm,Real.norm_eq_abs]

/-- The weight at the first leaf of the block is exactly the weight
used by the running union estimate. The two times can be reversed. -/
theorem union_turns {cut : ℝ} {side : Bool} {o a b y : ℝ} {U : Set ℝ}
    (hl : 0 ≤ L) (ps : 0 < σ) (cap : σ ≤ π / 8)
    (keep : leafX F G o y ∈ insideSpan L cut side) (same : y ∉ changedSpan F G L cut o a)
    (inside : ∀ t ∈ uIoc (leafTime F G a y) (leafTime F G b y), F.sectionPath y t ∈ rect L L) :
    let u := U.indicator (fun _ => (1 : ℝ)) y
    let duration := leafTime F G b y - leafTime F G a y
    leafJac F G o y * ENNReal.ofReal |leafTurns F G (binarySource P γ σ) a b y -
      (leafTurns F G (phaseSource P γ σ) a b y + (1 - cos γ) * (duration * u))| ≤
      ENNReal.ofReal (1 - cos γ) * unionFlight P .vertical |γ| F G cut side o a b U y := by
  intro u duration
  apply (mul_le_mul_right (binary_turns hl ps cap F γ y _ _ u inside) _).trans
  have mem : y ∈ (leafX F G o ⁻¹' insideSpan L cut side) \ changedSpan F G L cut o a := ⟨keep,same⟩
  rw [unionFlight,indicator_of_mem mem,
    lintegral_const_mul' _ _ (show leafJac F G o y ≠ ⊤ from ENNReal.ofReal_ne_top),mul_left_comm]
  exact le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
