module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Distortion
public import SquarePacking.WastedSpace.SharpWaste.Gap.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Minimum Jacobian along signed flow segments
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

/-- Coordinates are initial time and entering label. -/
def arrival (k : ℝ) (z : Point) : Point :=
  (F.position (z.1 + k) z.2, z.1 + k)

theorem arrival_continuous (k : ℝ) : Continuous (arrival F k) :=
  (F.continuous_position.comp
    ((continuous_fst.add continuous_const).prodMk continuous_snd)).prodMk
    (continuous_fst.add continuous_const)

/-- Multiplying the initial area element by the smallest relative
Jacobian along the flight gives this absolute density in label space. -/
def flightWeight (h : ℝ) (z : Point) :=
  ⨅ k : ↥(uIcc 0 h), ENNReal.ofReal (F.jacobian (z.1 + k.val) z.2)

theorem weight_measurable (hv : ContDiff ℝ 1 v) (h : ℝ) :
    Measurable (flightWeight F h) := by
  apply UpperSemicontinuous.measurable
  unfold flightWeight
  apply upperSemicontinuous_iInf
  intro k
  exact (ENNReal.continuous_ofReal.comp ((F.continuous_jacobian hv).comp
    ((continuous_fst.add continuous_const).prodMk continuous_snd))).upperSemicontinuous

theorem weight_le (hu : u ∈ uIcc 0 h) (z : Point) :
    flightWeight F h z ≤ ENNReal.ofReal (F.jacobian (z.1 + u) z.2) :=
  iInf_le (fun k : ↥(uIcc 0 h) => ENNReal.ofReal (F.jacobian (z.1 + k.val) z.2)) ⟨u,hu⟩

theorem weight_le_at {t : ℝ} {z : Point} (ht : t ∈ uIcc z.1 (z.1 + h)) :
    flightWeight F h z ≤ ENNReal.ofReal (F.jacobian t z.2) := by
  have hk : t - z.1 ∈ uIcc 0 h := by
    rw [mem_uIcc] at ht ⊢
    rcases ht with k|k
    · exact .inl ⟨by linarith [k.1],by linarith [k.2]⟩
    exact .inr ⟨by linarith [k.1],by linarith [k.2]⟩
  simpa only [add_sub_cancel] using weight_le F hk z

theorem weight_reverse (h : ℝ) (z : Point) :
    flightWeight F (-h) (z.1 + h,z.2) = flightWeight F h z := by
  have e : z.1 + h + -h = z.1 := by ring
  apply le_antisymm
  · refine le_iInf fun k => weight_le_at F ?_
    change z.1 + k.val ∈ uIcc (z.1 + h) (z.1 + h + -h)
    rw [e,uIcc_comm,mem_uIcc]
    rcases mem_uIcc.mp k.prop with b|b
    · exact .inl ⟨by linarith [b.1],by linarith [b.2]⟩
    exact .inr ⟨by linarith [b.1],by linarith [b.2]⟩
  refine le_iInf fun k => weight_le_at F ?_
  change z.1 + h + k.val ∈ uIcc z.1 (z.1 + h)
  rw [mem_uIcc]
  rcases mem_uIcc.mp k.prop with b|b
  · exact .inr ⟨by linarith [b.1],by linarith [b.2]⟩
  exact .inl ⟨by linarith [b.1],by linarith [b.2]⟩

def flightMeasure (h : ℝ) : Measure Point := volume.withDensity (flightWeight F h)

end SquarePacking.WastedSpace.SharpWaste.Gap
