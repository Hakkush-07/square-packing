module

public import SquarePacking.Deficiency.WallPhase.Fit
public import SquarePacking.Deficiency.LocalEstimates.Traces
public import SquarePacking.WastedSpace.SharpWaste.Spans.RemotePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed slopes at sampled sections

The raw slope has opposite signs on the two axes. Work with the signed
line profiles before applying the sign convention. Exterior sections have
their exact constant model and require no lower bound on the tilt. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open Spans WallShift

variable {n : ℕ} {L x z δ d p α η ε K : ℝ} {P : Packing (Fin n) L L}
    {dir : TransportDirection}

theorem exterior (hl : 0 ≤ L) (dir : TransportDirection) (out : x = -5 ∨ x = L + 5)
    (room : rowSpan z (1 / d) ⊆ Icc 0 L) (ε : ℝ) :
    Fit (phaseSection P.pinwheelCompletion dir x) 0 d z ε := by
  have phase : ∃ c, ‖c‖ = 1 ∧ ∀ u ∈ Icc (0 : ℝ) L,
      phaseSection P.pinwheelCompletion dir x u = c := by
    rcases out with rfl | rfl
    · exact ⟨1, norm_one, fun _ hu => left_phase P hl dir hu⟩
    exact ⟨gridPhase L, norm_gridPhase _, fun _ hu => right_phase P hl dir hu⟩
  obtain ⟨c, hc, h⟩ := phase
  refine ⟨c, hc, ?_⟩
  apply le_trans (b := ∫⁻ _ in rowSpan z (1 / d), (0 : ℝ≥0∞))
  · refine setLIntegral_mono' measurableSet_Icc ?_
    intro u hu
    simp [corrected, h u (room hu), gridPhase_zero]
  simp

theorem orient_gap (dir : TransportDirection) (a b : ℝ) :
    |orient dir a - orient dir b| = |a - b| := by
  cases dir with
  | vertical => rfl
  | horizontal => exact (congrArg abs (neg_sub_neg a b)).trans (abs_sub_comm b a)

private theorem scaled_band {v : ℝ} (pd : 0 < d) (near : |v / d - p| ≤ η)
    (lo : 3 * α + η ≤ |p|) (hi : |p| + η ≤ K) :
    |v| ∈ Icc (3 * α * d) (K * d) := by
  have h := abs_abs_sub_abs_le (v / d) p
  rw [abs_div, abs_of_pos pd] at h
  rw [mem_Icc, ← le_div_iff₀ pd, ← div_le_iff₀ pd]
  constructor <;> linarith [abs_le.mp (h.trans near)]

/-- Both axes, with the exceptional area restricted to any collection
of heights before choosing the columns. The value p is the signed
profile at the limiting height. -/
theorem models (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ : ℝ}, P.waste ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * e →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → ∀ dir : TransportDirection,
    let tile := P.pinwheelCompletion
    let d := e ^ 2
    ∃ S : Set Point, MeasurableSet S ∧
      (∀ J : Set ℝ, MeasurableSet J →
        volume (S ∩ Prod.snd ⁻¹' J) ≤ ENNReal.ofReal (C * E / d ^ 2) +
          ENNReal.ofReal (C * E / e) * volume J) ∧
      ∀ {x z p K η : ℝ}, (x,z) ∈ rect L L → (x,z) ∉ S →
        (K + α) * d ≤ δ / 2 → (K + α) ^ 2 * d ≤ α →
        3 * α + η ≤ |p| → |p| + η ≤ K →
        magnitude tile δ (across dir) (x,z) = |traceLine tile δ (across dir) x z| →
        |traceLine tile δ (across dir) x z / d - p| ≤ η →
        Fit (phaseSection tile dir x) (orient (across dir) p) d z
          ((1 + 12 * Real.pi) * α + 4 * Real.pi * η) := by
  obtain ⟨C, pc, test⟩ := LocalEstimates.signed_lines pa sa
  refine ⟨C, pc, ?_⟩
  intro n L P hl E e δ waste pe se large cut hs dir tile d
  obtain ⟨S, ms, cost, fit⟩ := test P hl waste pe se large cut hs dir
  refine ⟨S, ms, cost, ?_⟩
  intro x z p K η mem out small tiny lo hi scalar near
  let f := traceLine tile δ (across dir) x z
  have pd : 0 < d := sq_pos_of_pos pe
  have band := scaled_band pd near lo hi
  rw [← scalar, cross_magnitude] at band
  obtain ⟨c, hc, err⟩ := fit (x,z) mem out small tiny band
  have sign : reading tile δ dir (x,z).swap = -(orient (across dir) (f / d) * d) := by
    cases dir <;> simp [reading, orient, across, f, traceLine, TransportDirection.physical,
      div_mul_cancel₀ _ pd.ne']
  change d * (∫ v in rowSpan z (1 / d), sectionError (phaseSection tile dir x)
    c (reading tile δ dir (x,z).swap) v) ≤ _ at err
  rw [sign] at err
  have hd := P.pinwheelCompletion_disjoint hl hl
  have model := of_trace pd (measurable_phaseSection hd dir x)
    (norm_phaseSection tile dir x) hc err
  exact model.replace pd (by positivity) (norm_phaseSection tile dir x)
    (by rw [orient_gap]; exact near)

end SquarePacking.Deficiency.WallPhase
