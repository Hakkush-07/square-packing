module

public import SquarePacking.Deficiency.WallShift.Phase
public import SquarePacking.Deficiency.WallPhase.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local affine model with a free intercept

Multiply by the character of the predicted slope. When the slope or
the height coordinate changes, absorb the entire constant shift into
the intercept and pay only for the oscillation on the window. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open WallShift Spans

variable {H : ℝ → ℂ} {s t z d ε η : ℝ}

def Fit (H : ℝ → ℂ) (s d z ε : ℝ) :=
  ∃ c : ℂ, ‖c‖ = 1 ∧
    (∫⁻ x in rowSpan z (1 / d), ENNReal.ofReal ‖corrected H (s * d) x - c‖) ≤
      ENNReal.ofReal (ε * (1 / d))

theorem Fit.mono (a : Fit H s d z ε) (nd : 0 ≤ d) (le : ε ≤ η) : Fit H s d z η := by
  obtain ⟨c, hc, cost⟩ := a
  exact ⟨c, hc, cost.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

theorem of_trace (pd : 0 < d) (m : Measurable H) (unit : ∀ x, ‖H x‖ = 1)
    {c : ℂ} (hc : ‖c‖ = 1)
    (fit : d * (∫ x in rowSpan z (1 / d), sectionError H c (-(s * d)) x) ≤ ε) :
    Fit H s d z ε := by
  refine ⟨c, hc, ?_⟩
  have eq (x) : ‖corrected H (s * d) x - c‖ = sectionError H c (-(s * d)) x := by
    unfold sectionError sectionPhase corrected
    rw [← mul_one ‖H x - _‖, ← norm_gridPhase (s * d * x), ← norm_mul,
      sub_mul, mul_assoc c, ← gridPhase_add, show x * -(s * d) + s * d * x = 0 by ring,
      gridPhase_zero, mul_one]
  simp_rw [eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_sectionError m unit hc _
    (show volume (rowSpan z (1 / d)) ≠ ⊤ by rw [span_volume]; finiteness))
    (ae_of_all _ fun x => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, mul_one]
  exact (le_div_iff₀' pd).mpr fit

private theorem adjust (pd : 0 < d) (ne : 0 ≤ ε) (nη : 0 ≤ η)
    {c : ℂ} (hc : ‖c‖ = 1) {a : ℝ → ℝ} (A : ℝ) (unit : ∀ x, ‖H x‖ = 1)
    (cost : (∫⁻ x in rowSpan z (1 / d), ENNReal.ofReal ‖H x * gridPhase (a x) - c‖) ≤
      ENNReal.ofReal (ε * (1 / d)))
    (err : ∀ x ∈ rowSpan z (1 / d), |s * d * x - (a x + A)| ≤ η) :
    Fit H s d z (ε + 4 * Real.pi * η) := by
  refine ⟨c * gridPhase A, by rw [norm_mul, hc, norm_gridPhase, mul_one], ?_⟩
  let f := fun x => ENNReal.ofReal ‖H x * gridPhase (a x) - c‖
  have step (x) (hx : x ∈ rowSpan z (1 / d)) :
      ENNReal.ofReal ‖corrected H (s * d) x - c * gridPhase A‖ ≤
        f x + ENNReal.ofReal (2 * Real.pi * η) := by
    apply le_trans _ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    rw [add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (H x * gridPhase (a x) * gridPhase A) _).trans
    rw [← sub_mul, norm_mul, norm_gridPhase, mul_one, mul_assoc,
      ← gridPhase_add, corrected, ← mul_sub, norm_mul, unit, one_mul]
    exact add_le_add ((norm_gridPhase_sub_le ..).trans (by gcongr; exact err x hx)) le_rfl
  apply (setLIntegral_mono'
    (show MeasurableSet (rowSpan z (1 / d)) from measurableSet_Icc) step).trans
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, span_volume]
  apply (add_le_add cost le_rfl).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

theorem Fit.replace (model : Fit H t d z ε) (pd : 0 < d) (ne : 0 ≤ ε)
    (unit : ∀ x, ‖H x‖ = 1) (le : |t - s| ≤ η) :
    Fit H s d z (ε + 4 * Real.pi * η) := by
  obtain ⟨c, hc, cost⟩ := model
  refine adjust pd ne ((abs_nonneg _).trans le) hc (a := fun x => t * d * x)
    ((s - t) * d * z) unit cost ?_
  intro x hx
  have b : |x - z| ≤ 1 / d := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show s * d * x - (t * d * x + (s - t) * d * z) = (t - s) * (z - x) * d by ring,
    abs_mul, abs_mul, abs_of_pos pd, abs_sub_comm z]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul le b (abs_nonneg _)
    ((abs_nonneg _).trans le)) pd.le).trans_eq (by field_simp)

theorem Fit.transport {ι : Type} {tile : ι → UnitSquare} {δ l r y u : ℝ}
    {dir : TransportDirection} {v : Point → ℝ} {D : ℝ → ℝ} {F : TransverseFlow v l}
    (model : Fit H s d (move F y t z) ε)
    (budget : EntryBudget tile δ dir F r D) (hv : ContDiff ℝ 1 v)
    (hy : y ∈ Icc l r) (ht : t ∈ Icc l r) (pd : 0 < d)
    (pu : 0 ≤ u) (su : u ≤ 1) (ne : 0 ≤ ε) (unit : ∀ x, ‖H x‖ = 1)
    (safe : Safe F D y (1 / d) u (1 / d * u) z) :
    Fit (H ∘ move F y t) s d z (ε + (12 + 8 * Real.pi * |s|) * u) := by
  obtain ⟨c, hc, cost⟩ := model
  let f := fun x => ‖corrected H (s * d) x - c‖
  have b (x) : f x ≤ 2 := (norm_sub_le ..).trans_eq (by
    rw [corrected, norm_mul, norm_gridPhase, unit, hc]; norm_num)
  have small := mul_le_of_le_one_right (by positivity : 0 ≤ 1 / d) su
  have pay := (window_transport budget hv hy ht (by positivity) (by positivity) small
    safe f (fun _ => norm_nonneg _) b).trans (add_le_add cost le_rfl)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show ε * (1 / d) + 12 * (1 / d * u) = (ε + 12 * u) * (1 / d) by ring] at pay
  rw [show ε + (12 + 8 * Real.pi * |s|) * u =
    ε + 12 * u + 4 * Real.pi * (|s| * 2 * u) by ring]
  refine adjust pd (by positivity) (by positivity) hc (a := fun x => s * d * move F y t x)
    (s * d * (z - move F y t z)) (fun x => unit _) pay ?_
  intro x hx
  have b : |x - z| ≤ 1 / d := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have move_le := entry_spacing budget hv hy (by positivity) small safe b t ht
  rw [show s * d * x - (s * d * move F y t x + s * d * (z - move F y t z)) =
    -(s * d * (move F y t x - move F y t z - (x - z))) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_pos pd]
  exact (mul_le_mul_of_nonneg_left move_le (by positivity : 0 ≤ |s| * d)).trans_eq
    (by field_simp)

end SquarePacking.Deficiency.WallPhase
