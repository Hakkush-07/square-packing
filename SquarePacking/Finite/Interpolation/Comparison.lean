module

public import SquarePacking.Finite.Interpolation.Price
public import SquarePacking.Finite.StrictCover
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing a packing on two boards

The geometric input is local containment after pulling a tile back, a
one-tile rotation estimate and a bound at each cut. The measures may have
line components. Only the input tiles need have disjoint interiors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.Interpolation

/-- A common map sends each closed comparison tile into the open input tile.
For the first family the map contracts and rescales, for the second it only rescales. -/
structure Lift (s : ℝ) where
  tile : UnitSquare → UnitSquare
  project : Point → Point
  inside : ∀ q : UnitSquare, q.closedTile ⊆ rect s s →
    MapsTo project (tile q).closedTile q.openTile

/-- The two new families can be summed against singular measures without
counting any shared boundary. -/
theorem Lift.sum_le {s : ℝ} (d : Lift s) {n : ℕ} (P : Packing (Fin n) s s)
    {μ : Measure Point} (hf : μ univ ≠ ⊤) :
    ∑ i, μ.real (d.tile (P.tile i)).closedTile ≤ μ.real univ := by
  have hd : Pairwise fun i j =>
      Disjoint (d.tile (P.tile i)).closedTile (d.tile (P.tile j)).closedTile :=
    fun i j hij => disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (P.disjoint hij) (d.inside _ (P.contained i) hi)
        (d.inside _ (P.contained j) hj)
  rw [← measureReal_iUnion_fintype hd
    (fun i => (d.tile (P.tile i)).isClosed_closedTile.measurableSet)
    (fun _ => ((measure_mono (subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne)]
  exact measureReal_mono (subset_univ _) hf

/-- The normal coordinate indexes a cut simultaneously on all four walls.
The variation measure pays for density jumps. The remaining wall measure
pays for lines and residual area. Both use this same integration argument. -/
structure Cuts {s : ℝ} (d : Lift s) (weight bound : ℝ) where
  μ : Measure ℝ
  finite : μ univ ≠ ⊤
  mass : μ.real univ ≤ weight
  charge : UnitSquare → ℝ → ℝ
  integrable : ∀ q : UnitSquare, q.closedTile ⊆ rect s s → Integrable (charge q) μ
  /-- On each cut, one measure pays all individual chords. Its density is
  the expanded ramp. The midpoint version also puts atoms at the shoulders. -/
  envelope : ∀ᵐ y ∂μ, ∃ ν : Measure Point, ν univ ≠ ⊤ ∧ ν.real univ ≤ bound ∧
    ∀ q : UnitSquare, q.closedTile ⊆ rect s s → charge q y ≤ ν.real (d.tile q).closedTile

namespace Cuts

variable {s weight bound : ℝ} {lift : Lift s} (d : Cuts lift weight bound)

def loss (q : UnitSquare) := ∫ y, d.charge q y ∂d.μ

theorem sum_le {n : ℕ} (P : Packing (Fin n) s s) (hb : 0 ≤ bound) :
    ∑ i, d.loss (P.tile i) ≤ bound * weight := by
  let : IsFiniteMeasure d.μ := ⟨lt_top_iff_ne_top.mpr d.finite⟩
  have hi (i : Fin n) := d.integrable _ (P.contained i)
  have perCut : ∀ᵐ y ∂d.μ, ∑ i, d.charge (P.tile i) y ≤ bound := by
    filter_upwards [d.envelope] with y hy
    obtain ⟨ν, hf, hb, pay⟩ := hy
    exact (Finset.sum_le_sum fun i _ => pay _ (P.contained i)).trans
      ((lift.sum_le P hf).trans hb)
  calc
    _ = ∫ y, ∑ i, d.charge (P.tile i) y ∂d.μ :=
      (integral_finsetSum _ fun i _ => hi i).symm
    _ ≤ ∫ _ : ℝ, bound ∂d.μ :=
      integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) (integrable_const _) perCut
    _ ≤ bound * weight := by
      rw [integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left d.mass hb

end Cuts

namespace Board

variable (b : Board)

/-- A decomposition of a covering measure on the uncontracted board.
Only the central square and the four wall strips are extracted. -/
structure Cover where
  rest : Measure Point
  wall : Measure Point
  finite : rest univ ≠ ⊤
  wallFinite : wall univ ≠ ⊤
  total : rest.real univ + wall.real univ ≤ b.u
  core : wall.real univ = b.w ^ 2 + 4 * b.w * b.q
  covers : ∀ q : UnitSquare, q.closedTile ⊆ rect b.L b.L →
    1 ≤ rest.real q.closedTile + wall.real q.closedTile

/-- Inputs from the two-board geometry for one choice of ramp and contraction.
The proof needs only the selected layers of the profile at this parameter. -/
structure Comparison (c : b.Cover) (t : ℝ) where
  old : Lift (b.side t)
  short : Lift (b.side t)
  fits : ∀ q : UnitSquare, q.closedTile ⊆ rect (b.side t) (b.side t) →
    (old.tile q).closedTile ⊆ rect b.L b.L
  wall : Measure Point
  finite : wall univ ≠ ⊤
  core : wall.real univ = (b.w - t * b.W) ^ 2 + 4 * (b.w - t * b.W) * b.q
  jumps : Cuts short (b.variationAt (b.chosen t)) (t * b.jumpRate t)
  lines : Cuts old (b.remaining (b.chosen t)) (t * b.lineRate t)
  rotation : ∀ q : UnitSquare, q.closedTile ⊆ rect (b.side t) (b.side t) →
    c.wall.real (old.tile q).closedTile ≤
      wall.real (short.tile q).closedTile + jumps.loss q + lines.loss q

variable {b} {n : ℕ} {t : ℝ}

theorem Cover.direct (c : b.Cover) (hu : b.u < n) : b.L ≤ minimumSide n := by
  by_contra! h
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained n
  obtain ⟨tile, hc, hd⟩ := P.exists_closed_disjoint hx hx h h
  have sum_le (μ : Measure Point) (hf : μ univ ≠ ⊤) :
      ∑ i, μ.real (tile i).closedTile ≤ μ.real univ := by
    rw [← measureReal_iUnion_fintype hd (fun i => (tile i).isClosed_closedTile.measurableSet)
      (fun _ => ((measure_mono (subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne)]
    exact measureReal_mono (subset_univ _) hf
  apply hu.not_ge
  calc
    _ = ∑ _ : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i, (c.rest.real (tile i).closedTile + c.wall.real (tile i).closedTile) :=
      Finset.sum_le_sum fun i _ => c.covers _ (hc i)
    _ ≤ b.u := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add (sum_le _ c.finite) (sum_le _ c.wallFinite)).trans c.total

/-- The packing bound follows by summing two disjoint families and integrating
the chord charges. No disjointness between the two families is required. -/
theorem Comparison.capacity {c : b.Cover} (d : b.Comparison c t) (ht : 0 ≤ t) (ht' : t < 1)
    (P : Packing (Fin n) (b.side t) (b.side t)) : (n : ℝ) ≤ b.price t := by
  have hw := b.W_pos
  have hr := b.ramp
  have hp := sub_pos.mpr ht'
  have a := d.jumps.sum_le P (by unfold jumpRate; positivity)
  have l := d.lines.sum_le P (by unfold lineRate; positivity)
  calc
    _ = ∑ _ : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i, (c.rest.real (d.old.tile (P.tile i)).closedTile +
        (d.wall.real (d.short.tile (P.tile i)).closedTile +
          d.jumps.loss (P.tile i) + d.lines.loss (P.tile i))) :=
      Finset.sum_le_sum fun i _ => (c.covers _ (d.fits _ (P.contained i))).trans
        (add_le_add le_rfl (d.rotation _ (P.contained i)))
    _ ≤ c.rest.real univ + (d.wall.real univ +
        t * b.jumpRate t * b.variationAt (b.chosen t) +
        t * b.lineRate t * b.remaining (b.chosen t)) := by
      simp only [Finset.sum_add_distrib]
      exact add_le_add (d.old.sum_le P c.finite)
        (add_le_add (add_le_add (d.short.sum_le P d.finite) a) l)
    _ ≤ b.price t := by
      rw [price, rate, turn_eq, cost, d.core]
      linarith only [c.total, c.core]

theorem Comparison.lower {c : b.Cover} (d : b.Comparison c t) (ht : 0 ≤ t) (ht' : t < 1)
    (h : b.price t < n) : b.side t < minimumSide n := by
  by_contra! hf
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp hf
  exact h.not_ge (d.capacity ht ht' P)

end Board
end SquarePacking.Finite.Interpolation
