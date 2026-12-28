module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlatSections
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceExceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A flatness exception on the selected return rectangles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open TraceGrid

/-- A single label test can pass several path properties at once.
The exceptional width in the flight test is integrated only over
the selected columns. The same estimate applies to all return families. -/
theorem trace_flat {β D' shift radius err W pad width Z' : ℝ} {Good : Point → Prop}
    {k' : ℕ} {U : Set ℝ} {J' : Finset (ℕ × ℕ)}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (pair : TransversePair (f true).flow (f false).flow) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (px : 0 < x) (pg : 0 < g)
    (near : g * |stride * v| ≤ radius * x ^ 12)
    (pos : 0 < D') (small : 196 * |β| ≤ 1) (narrow : 16 * D' < g * |stride * v| / 4)
    (dir : |shift| ≤ D') (slow : ∀ z, |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * |β|)
    (nw : 0 ≤ width) (mu : MeasurableSet U)
    (flat : ∀ z : Point, z.1 ∈ Icc 0 L →
      (f false).flow.position y ((f false).flow.label z.swap) ∈ Icc 0 L →
      (f false).flow.label z.swap ∉ U → Good z)
    (size : (J'.card : ℝ) * (16 * D') ≤ Z')
    (rows : ∀ k ∈ J', k.1 ∈ Msh.nodes.wholeStarts ∪ Msh.gaps ∧ k.1 ≠ 0)
    (box : ∀ k ∈ J', tube D' shift β k.2 (Msh.traceHeight D' k) ⊆ rect L L) :
    ∃ E₀ : Set Point, MeasurableSet E₀ ∧
      volume E₀ ≤ ENNReal.ofReal (7 * Z' * (width + x ^ 11)) ∧
      ∀ k ∈ J', ∀ z ∈ tube D' shift β k.2 (Msh.traceHeight D' k), z ∉ E₀ →
        Good z := by
  let G := (f false).flow
  let Q := fun k : ℕ × ℕ => tube D' shift β k.2 (Msh.traceHeight D' k) ∩
    (fun z : Point => G.label z.swap) ⁻¹' U
  have cont : Continuous G.label :=
    continuous_iff_continuousAt.mpr fun z => (G.hasFDerivAt_label pair.other z).continuousAt
  have meas (k) : MeasurableSet (Q k) :=
    (measurable_tube ..).inter (mu.preimage (cont.measurable.comp measurable_swap))
  have radius' : 8 * D' ≤ radius * x ^ 12 := by linarith only [narrow,near,pos]
  have each (k) (hk : k ∈ J') : volume (Q k) ≤
      ENNReal.ofReal (98 * D') * (ENNReal.ofReal width + ENNReal.ofReal (x ^ 11)) :=
    omitted_area slow dir small radius' (test _ (Msh.retained k.1).1) board (meas k)
      (fun _ hz => hz.2) (j := k.2) inter_subset_left (inter_subset_left.trans (box k hk))
  refine ⟨⋃ k ∈ J', Q k,MeasurableSet.biUnion J'.countable_toSet (fun k _ => meas k),?_,?_⟩
  · apply ((measure_biUnion_finset_le ..).trans (Finset.sum_le_sum each)).trans
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add nw (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [size,show 0 ≤ (J'.card : ℝ) * D' by positivity]
  intro k hk z hz out
  have here := (box k hk hz).1
  have back := Msh.tube_section ready pair hy board test step px pg near pos small narrow
    dir slow (rows k hk).1 (rows k hk).2 hz here
  exact flat z here back (fun h => out (mem_iUnion₂.mpr ⟨k,hk,hz,h⟩))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
