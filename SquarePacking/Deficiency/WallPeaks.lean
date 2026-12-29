module

public import SquarePacking.Deficiency.WallPeaks.Ends
public import SquarePacking.Deficiency.WallPeaks.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local peak and profile bounds on paired trajectories

Take the uncut profile in the secant comparison. Its majorant is
controlled by half the local variation above the cutoff, a floor
error and the cutoff itself. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPeaks

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows WallPhase

theorem peaks {n : ℕ} {L l r δ W U Y e α β K J A ρ ξ D b γ η : ℝ}
    {P : Packing (Fin n) L L} {dir : TransportDirection}
    {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
    {cost : ℝ → ℝ} {y t h p u μ ν d k σ τ a c : ℝ} {S B Z T : Set ℝ}
    (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (early : l ≤ -10) (late : L + 10 ≤ r)
    (data : profiles Q R l r K ρ η) (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (fin : longitudinal Q R W ν μ ≠ ∞)
    (first : Endpoint P.pinwheelCompletion dir δ d L k σ τ y a B Z)
    (last : Endpoint P.pinwheelCompletion dir δ d L k σ τ t c B T)
    (nk : 0 ≤ k * d) (bd : k * d ≤ δ) (low : 3 * (k * d) ≤ μ)
    (budget : EntryBudget P.pinwheelCompletion δ dir F r cost)
    (ms : MeasurableSet S) (mb : MeasurableSet B)
    (safe : ∀ z ∈ S, Safe F cost y p u (p * u) (z + h))
    (follow : ∀ z ∈ S, ∃ i, ∀ x, move F y x (z + h) ∈ strip (Q i) x)
    (inside : ∀ z ∈ S, partner F y h z ∈ B) :
    let M := majorant Q R F W μ y t h
    let T := traceAt Q R F W y h
    let V := magnitude P.pinwheelCompletion δ (across dir) ∘ flight F y (fun z => z + h)
    Measurable M ∧ (∀ z, 0 ≤ M z) ∧
      (∀ z ∈ S, ∀ x ∈ Icc y t, T (x,z) ≤ M z) ∧
      (∫⁻ z in S, ENNReal.ofReal (M z)) ≤
        ENNReal.ofReal μ * volume S + ENNReal.ofReal (1 + u) *
          (ENNReal.ofReal (1 / 2) * high Q R W μ y t B +
            ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste))) ∧
      iterated (Icc y t) S (fun a => ENNReal.ofReal |V a - T a|) ≤
        ENNReal.ofReal (1 + u) *
          movingError W Q R (magnitude P.pinwheelCompletion δ dir) F.position := by
  intro M T' V
  obtain ⟨_,_,flow⟩ := packing_flow
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs dir).1
  have hy : y ∈ Icc l r := by
    have h := first.time hl
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have span (i) : Icc y t ⊆ Icc (R i).first (R i).last :=
    Icc_subset_Icc (by linarith [(data i).1.2,(first.time hl).1])
      (by linarith [(data i).2.1.1,(last.time hl).2])
  have finite := grid_finite pw (charge_high grid span ν μ) fin
  refine ⟨measurable_const.add ((cell_measurable fun _ => measurable_const).comp
      (partner_measurable hv y h)),?_,?_,
    majorant_bound grid hl pw sg nf budget hv hy ms mb safe follow inside R μ t,
    moving_bound grid hl hp hs data pw budget hy ms safe follow span⟩
  · intro z
    exact add_nonneg (by linarith : 0 ≤ μ) (cell_nonneg (fun i _ =>
      peak_add_nonneg (grid.tube i).scaled.toBasic _ _ _ _) _)
  intro z hz x hx
  obtain ⟨i,hi⟩ := partner_cell grid (follow z hz)
  dsimp only [T',M,majorant,traceAt]
  rw [cell_eval pw _ hi,cell_eval pw _ hi]
  have tube := grid.tube i
  exact peak_add hx (endpoint first hl hp hs nk bd low tube.scaled.toBasic tube.axis tube.slope _)
    (endpoint last hl hp hs nk bd low tube.scaled.toBasic tube.axis tube.slope _) (finite i)

end SquarePacking.Deficiency.WallPeaks
