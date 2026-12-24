module

public import SquarePacking.Finite.SixDeletions.Directions
public import SquarePacking.Finite.SevenDeletions.Lines

/-! # Six deletions on shortened boards

The checker supplies clipped segments and a subset of the directional
selectors at each positive tilt. Strict enlargement allows a small turn
of each square, so the original packing may contain upright tiles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite
namespace SixDeletions.Shortened

open SevenDeletions Replay

structure Board where
  grid : ℕ
  resolution : ℕ
  units : ℕ
  cut : ℕ
  seeds : ℕ
  lines : ℕ
  selectors : ℕ
  threshold : ℕ

def seven : Board := ⟨7, 14, 997920000, 55883520, 3381, 37605839768, 5324476760, 998379455⟩
def eight : Board := ⟨8, 10, 1000000000, 19600000, 1417, 51769605796, 6241398264, 1000189726⟩

def Board.count (b : Board) := b.grid ^ 2 - 6
def Board.edge (b : Board) := b.grid * b.units - b.cut
def Board.side (b : Board) : ℝ := (b.edge : ℝ) / b.units

/-- The line estimates refer to actual lengths, before rounding up the
total cost. Each selector index is paid at most once per tile. -/
def Board.Checked (b : Board) : Prop :=
  ∃ (A : SevenDeletions.Lines) (tags : Fin (8 * b.seeds) → Tag),
    A.cost ≤ b.lines ∧
    (∀ i, (tags i).units = b.units) ∧
    (∑ i, (tags i).weight) = b.selectors ∧
    ∀ q : UnitSquare, q.closedTile ⊆ rect b.side b.side → Tilted q →
    ∃ (score : ℝ) (paid : Finset (Fin (8 * b.seeds))),
      A.Credit (Prod.snd ⁻¹' q.closedTile) score ∧
      (∀ j ∈ paid, (tags j).passes (read q)) ∧
      (b.threshold : ℝ) ≤ score + ∑ j ∈ paid, ((tags j).weight : ℝ)

/-- The two types of charge each have a separate global budget. -/
theorem Board.lower {b : Board} (check : b.Checked)
    (budget : b.lines + b.selectors < b.count * b.threshold) :
    b.side ≤ minimumSide b.count := by
  classical
  obtain ⟨A, tags, cost, _, fees, boxes⟩ := check
  by_contra! small
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained b.count
  obtain ⟨tile, fit, tilt, hd⟩ := exists_tilted P hx small
  let hit (i : Fin b.count) : Set Parameter := Prod.snd ⁻¹' (tile i).closedTile
  have disj : Pairwise fun i j => Disjoint (hit i) (hit j) :=
    fun _ _ h => Disjoint.preimage Prod.snd (hd h)
  have lines : ∑ i, A.μ.real (hit i) ≤ b.lines := by
    rw [← measureReal_iUnion_fintype disj
      (fun i => measurable_snd (tile i).isClosed_closedTile.measurableSet)
      (fun _ => measure_ne_top _ _)]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans (A.total.le.trans cost)
  have selectors : ∑ i, ∑ j, (tags j).selector.charge (tile i) ≤ (b.selectors : ℝ) := by
    rw [Finset.sum_comm, ← fees, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => (tags j).selector.sum_le tile hd
  have bad : (b.count : ℝ) * b.threshold ≤ (b.lines : ℝ) + b.selectors := calc
    _ = ∑ _ : Fin b.count, (b.threshold : ℝ) := by simp
    _ ≤ ∑ i, (A.μ.real (hit i) + ∑ j, (tags j).selector.charge (tile i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨score, paid, seg, ok, le⟩ := boxes _ (fit i) (tilt i)
      exact le.trans (add_le_add (A.credit seg) (Tag.paid_le ok))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add lines selectors
  exact budget.not_ge (by exact_mod_cast bad)

end SixDeletions.Shortened

open SixDeletions.Shortened

theorem minimumSide_43_lower (check : seven.Checked) : 6.944 ≤ minimumSide 43 := by
  have h := Board.lower check (by decide)
  norm_num [Board.side, Board.edge, Board.count, seven] at h ⊢
  exact h

theorem minimumSide_58_lower (check : eight.Checked) : 7.9804 ≤ minimumSide 58 := by
  have h := Board.lower check (by decide)
  norm_num [Board.side, Board.edge, Board.count, eight] at h ⊢
  exact h

end SquarePacking.Finite
