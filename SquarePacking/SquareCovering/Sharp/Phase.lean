module

public import SquarePacking.SquareCovering.Sharp.Completion
public import SquarePacking.SquareCovering.Rigidity.Current
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full-tile phase in a covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Rigidity.Current

variable {ι : Type*} {Q : ι → UnitSquare} {d : TransportDirection} {p : Point}
  {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- In section coordinates the second coordinate is time. Add the jump of
each incident tile to the background, including on the exterior grid.
The sum is locally finite on the completed covers below. -/
def fullPhase (d : TransportDirection) (Q : ι → UnitSquare) (p : Point) : ℂ :=
  gridPhase p.2 + ∑' i, (d.sectionTile (Q i)).closedTile.indicator
    (jump (d.sectionTile (Q i))) p

theorem measurable_fullPhase [Countable ι] (d : TransportDirection) (Q : ι → UnitSquare) :
    Measurable (fullPhase d Q) := by
  apply (continuous_gridPhase.comp continuous_snd).measurable.add
  exact Measurable.tsum fun i => (continuous_jump _).measurable.indicator
    (d.sectionTile (Q i)).isClosed_closedTile.measurableSet

theorem phase_sum (s : Finset ι) (mem : ∀ i, i ∈ s ↔ d.physical p ∈ (Q i).closedTile) :
    fullPhase d Q p = gridPhase p.2 + ∑ i ∈ s, jump (d.sectionTile (Q i)) p := by
  rw [fullPhase, tsum_eq_sum (s := s)]
  · congr 1
    exact Finset.sum_congr rfl fun i hi => indicator_of_mem
      (by rw [d.closedTile_sectionTile]; exact (mem i).mp hi) _
  · exact fun i hi => indicator_of_notMem (by
      rw [d.closedTile_sectionTile]; exact mt (mem i).mpr hi) _

/-- The background occurs with coefficient one minus the multiplicity. -/
theorem phase_balance (s : Finset ι) (mem : ∀ i, i ∈ s ↔ d.physical p ∈ (Q i).closedTile) :
    fullPhase d Q p = (∑ i ∈ s, (d.sectionTile (Q i)).verticalPhase p) -
      (s.card - 1 : ℂ) * gridPhase p.2 := by
  rw [phase_sum s mem]
  simp only [jump, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem jumps (d : TransportDirection) (Q : ι → UnitSquare) (p : Point)
    (s : Finset ι) : ‖∑ i ∈ s, jump (d.sectionTile (Q i)) p‖ ≤ 2 * s.card := by
  apply (norm_sum_le ..).trans
  have each (i : ι) : ‖jump (d.sectionTile (Q i)) p‖ ≤ 2 := by
    unfold jump UnitSquare.verticalPhase
    simpa [one_add_one_eq_two] using norm_sub_le
      (gridPhase ((d.sectionTile (Q i)).verticalLift p)) (gridPhase p.2)
  simpa [mul_comm] using Finset.sum_le_sum (s := s) fun i _ => each i

/-- Subtract any one incident character. Only the other tiles contribute. -/
theorem phase_error (s : Finset ι) (mem : ∀ i, i ∈ s ↔ d.physical p ∈ (Q i).closedTile)
    {j : ι} (hit : d.physical p ∈ (Q j).closedTile) :
    ‖fullPhase d Q p - (d.sectionTile (Q j)).verticalPhase p‖ ≤ 2 * (s.card - 1 : ℝ) := by
  classical
  have hj := (mem j).mpr hit
  rw [phase_sum s mem, ← Finset.add_sum_erase _ _ hj]
  have eq : gridPhase p.2 + (jump (d.sectionTile (Q j)) p +
      ∑ i ∈ s.erase j, jump (d.sectionTile (Q i)) p) - (d.sectionTile (Q j)).verticalPhase p =
      ∑ i ∈ s.erase j, jump (d.sectionTile (Q i)) p := by
    unfold jump
    ring
  rw [eq]
  apply (jumps d Q p (s.erase j)).trans
  rw [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]

theorem incident (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L) (x : Point) :
    ∃ s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))),
      (s.card : ℝ≥0∞) ≤ localCount 1 ∧
      ∀ i, i ∈ s ↔ x ∈ (complete t L i).closedTile := by
  classical
  obtain ⟨a, b, _, h⟩ := completed_count c hl opt x zero_le_one
  have center : x ∈ disk x 1 := Metric.mem_ball_self zero_lt_one
  refine ⟨a.filter fun i => x ∈ (complete t L i).closedTile,
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans b, fun i => ?_⟩
  exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨h i x center hi, hi⟩⟩

/-- A uniform bound even at vertices, where the density identity need not hold. -/
theorem phase_bound (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) (p : Point) :
    ‖fullPhase d (complete t L) p‖ ≤ 1 + 2 * (localCount 1).toReal := by
  obtain ⟨s, b, mem⟩ := incident c hl opt (d.physical p)
  rw [phase_sum s mem]
  apply (norm_add_le ..).trans
  rw [norm_gridPhase]
  have count : (s.card : ℝ) ≤ (localCount 1).toReal := by
    simpa using ENNReal.toReal_mono (localCount_ne_top _) b
  exact add_le_add le_rfl ((jumps d _ _ s).trans (by gcongr))

/-- At ordinary physical points the error is paid once by the density,
uniformly for either direction and every choice of owner. -/
theorem completed_phase_error (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (opt : n = number ⊤ L) :
    ∀ᵐ x ∂volume, ∀ (d : TransportDirection) i, x ∈ (complete t L i).closedTile →
      ‖fullPhase d (complete t L) (d.physical.symm x) -
        (d.sectionTile (complete t L i)).verticalPhase (d.physical.symm x)‖ ≤
        2 * excessDensity t L x := by
  filter_upwards [completed_density t hl] with x he
  obtain ⟨s, _, mem⟩ := incident c hl opt x
  rw [tsum_eq_sum (s := s) (fun i hi => indicator_of_notMem (mt (mem i).mpr hi) _),
    Finset.sum_congr rfl (fun i hi => indicator_of_mem ((mem i).mp hi) (1 : Point → ℝ))] at he
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at he
  intro d i hi
  apply le_trans (phase_error (d := d) (Q := complete t L) (j := i) s
    (by simpa using mem) (by simpa using hi))
  linarith only [he]

end SquarePacking.SquareCovering.Sharp
