module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.OffTests
import Mathlib.Tactic.Linarith

/-! # The clipped phase and off-interval readings on the measured mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)


namespace BandMesh

def offSection (i : ℕ) :=
  Icc (0 : ℝ) L \ ((Msh.intervals i).run false ∪ (Msh.intervals i).run true)

def anchors (i : ℕ) (w : ℝ) :=
  clippedAnchors (f true).flow (f false).flow (Msh.intervals i) side (Msh.labelsAt i) w Msh.labels

def character (β : ℝ) (i : ℕ) := leafCharacter P (f false).flow β (Msh.labelsAt i)

def potential (β d w : ℝ) (i : ℕ) :=
  clippedValue (Msh.character β i) d w (Msh.anchors i w)

theorem anchor_width (i : ℕ) (w : ℝ) :
    volume (Msh.anchors i w) ≤ ENNReal.ofReal H := by
  apply le_trans _ (Msh.fixed.2.2 (Msh.labelsAt i))
  exact measure_mono fun _ hx => hx.1.1

theorem potential_bound (β w : ℝ) {d : ℝ} (nd : 0 ≤ d) (i : ℕ) :
    Msh.potential β d w i ≤ ENNReal.ofReal d * ENNReal.ofReal H := by
  apply le_trans _ (mul_le_mul_right (Msh.anchor_width i w) _)
  rw [← setLIntegral_const]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (clippedMean_bounds _ _ nd x).2

theorem off_window {i : ℕ} {w c : ℝ}
    (mem : c ∈ Msh.anchors i w) : Icc c (c + w) ⊆ Msh.offSection i := by
  have sub : Icc c (c + w) ⊆ Icc 0 L := Icc_subset_Icc mem.1.1.1.1 mem.1.2.2.2.2
  exact fun _ hx => ⟨sub hx,disjoint_left.mp (clippedAnchors_off mem).2 hx⟩

/-- Read the off-interval estimate on every retained node. Its exceptional
set works for all subintervals, irrespective of the choice of windows. -/
def OffReadings (σ : ℝ) :=
  ∀ i ≤ Msh.nodes.m, OffEnd P (f false).flow δ σ (Msh.labelsAt i)
    (Msh.offSection i) (2 * ENNReal.ofReal τ)

theorem readings {Q : Set Point} (clear : OffSlope P δ σ p Q)
    (test : ∀ z, ok z → AvoidsArea (f false).flow L y τ Q z) : Msh.OffReadings σ := by
  intro i hi
  have trace := history_trace (test _ (Msh.retained i).1) (Msh.retained i).2 (Msh.matched i hi)
  exact HistoryTrace.off_end trace clear sdiff_subset disjoint_sdiff_left

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
