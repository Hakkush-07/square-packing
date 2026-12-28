module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CutMass
import Mathlib.Tactic.Linarith

/-! # Two physical intervals read on a common sampled leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

/-- Abscissas on the sampled leaf. The field only needs to agree with
the two intervals on the board and outside a single small set. -/
structure Snapshot (L cut τ : ℝ) where
  run : Bool → Set ℝ
  interval : ∀ side, OrdConnected (run side)
  nonempty : ∀ side, (run side).Nonempty
  below : run false ⊆ Icc 0 cut
  above : run true ⊆ Icc cut L
  bad : Set ℝ
  measurable : MeasurableSet bad
  small : volume bad ≤ ENNReal.ofReal τ

namespace Snapshot

variable {L cut τ : ℝ} (A : Snapshot L cut τ)

def Reads (C : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Icc 0 L, x ∉ A.bad →
    f x = (A.run false ∪ A.run true).indicator (fun _ => C) x

def labels (F : TransverseFlow v s) (G : TransverseFlow w r) (c : ℝ) (side : Bool) :=
  leafX F G c ⁻¹' A.run side

theorem labels_measurable (h : TransversePair F G) (c : ℝ) (side : Bool) :
    MeasurableSet (A.labels F G c side) :=
  (h.ordered_x c).monotone.measurable (A.interval side).measurableSet

theorem labels_interval (h : TransversePair F G) (c : ℝ) (side : Bool) :
    OrdConnected (A.labels F G c side) :=
  (A.interval side).preimage_mono (h.ordered_x c).monotone

end Snapshot

/-- One unit for a change and zero for persistence, in entering labels. -/
def flipAt (U V : Set ℝ) (y : ℝ) :=
  (V \ U).indicator (fun _ => (1 : ℝ≥0∞)) y + (U \ V).indicator (fun _ => (1 : ℝ≥0∞)) y

theorem flip_measurable {U V : Set ℝ} (mu : MeasurableSet U) (mv : MeasurableSet V) :
    Measurable (flipAt U V) :=
  (measurable_const.indicator (mv.diff mu)).add (measurable_const.indicator (mu.diff mv))

theorem flip_le (U V : Set ℝ) (y : ℝ) : flipAt U V y ≤ 1 := by
  by_cases a : y ∈ U <;> by_cases b : y ∈ V <;> simp [flipAt,a,b]

theorem flip_zero {U V : Set ℝ} {y : ℝ} (a : y ∉ U) (b : y ∉ V) : flipAt U V y = 0 := by
  simp [flipAt,a,b]

theorem flip_change {U V : Set ℝ} {y : ℝ} {C f g : ℝ}
    (a : f = U.indicator (fun _ => C) y) (b : g = V.indicator (fun _ => C) y) :
    ENNReal.ofReal C * flipAt U V y ≤ ENNReal.ofReal |f - g| := by
  rw [a,b]
  by_cases hy : y ∈ U <;> by_cases hz : y ∈ V <;>
    simp [flipAt,hy,hz,le_abs_self]

end SquarePacking.WastedSpace.SharpWaste.Gap
