module

public import SquarePacking.Deficiency.WallEndpoints.Widths
public import SquarePacking.Deficiency.WallEndpoints.Selection
public import SquarePacking.Deficiency.PhysicalWindows.LongGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coverage throughout the trajectory

Remove the countable set of grid edges at the starting section. Each
remaining covered sample stays in the same open strip for all times.
The exceptional width accounts for both retention tests. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Spans Filter

variable {n : ℕ} {L δ l r W U Y e α β K J A ρ ξ D h γ : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {I : Finset ℤ} {V : ↥I → Tube P.pinwheelCompletion δ}

theorem follow {y z : ℝ} (G : Grid F r W U Y e α β K J A ρ ξ D h γ I V)
    (hy : y ∈ Icc l r) (hz : z ∈ Icc 0 L)
    (out : z ∉ range (fun i : ℤ => F.position y (edge W i)))
    (sel : Selected F r Y e α β (W + 2 * U) y z) :
    ∃ i : ↥I, ∀ t, move F y t z ∈ strip (V i) t := by
  obtain ⟨i, mem⟩ := G.cover y hy z hz _ (F.position_label (z, y)) sel
  rw [closedStrip, (G.tube i).pos, (G.tube i).left, (G.tube i).right] at mem
  have low := lt_of_le_of_ne mem.1 (fun eq => out ⟨i.val, eq⟩)
  have high := lt_of_le_of_ne mem.2 (fun eq => out ⟨i.val + 1, eq.symm⟩)
  refine ⟨i, fun t => ?_⟩
  rw [strip, (G.tube i).pos, (G.tube i).left, (G.tube i).right, move,
    mem_Ioo, (F.strictMono_position t).lt_iff_lt, (F.strictMono_position t).lt_iff_lt]
  constructor <;> apply (F.strictMono_position y).lt_iff_lt.mp <;> rw [F.position_label (z, y)]
  · exact low
  exact high

theorem coverage {Y α η : ℝ} (big : 10 ≤ Y) (pa : 0 < α) (tol : 0 < η) :
    ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let W := E ^ (1 / 8 : ℝ)
    let U := E ^ (1 / 9 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
    ∀ {d : TransportDirection}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) (left e)),
    ∀ y ∈ Icc (left e) (right L e), ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (η * (E / e)) ∧
      ∀ z ∈ Icc 0 L, z ∉ X →
      (∀ {K J A ρ ξ D h γ : ℝ} {I : Finset ℤ} {V : ↥I → Tube P.pinwheelCompletion δ},
        Grid F (right L e) W U Y e α β K J A ρ ξ D h γ I V →
        ∃ i : ↥I, ∀ t, move F y t z ∈ strip (V i) t) ∧
      ∀ t ∈ Icc (-10 : ℝ) (L + 10),
        transverseFlat P (across d) Y e α (t, move F y t z) := by
  obtain ⟨C, pc, pick⟩ := selection (by linarith : 0 < Y) pa
  filter_upwards [label_scales zero_lt_one 1 Y, width_scales big pc tol] with E sizes widths
  intro δ e W U β n L P hl waste d F y hy
  obtain ⟨_, hp, hs, pu, su, large, cut, sq, pe, _, _, pad⟩ := sizes
  obtain ⟨pt, st, pb, cost⟩ := widths
  obtain ⟨start, entry, stop, _, _⟩ := horizon hl e
  obtain ⟨X, mx, cx, keep⟩ := pick P hl waste hp hs start entry stop pu
    (by linarith only [su]) large cut pt st pb F y hy
  rw [sq] at keep
  let edges := range (fun i : ℤ => F.position y (edge W i))
  have count : edges.Countable := countable_range _
  refine ⟨X ∪ edges, mx.union count.measurableSet, (measure_union_le ..).trans ?_, ?_⟩
  · rw [count.measure_zero volume, add_zero]
    exact cx.trans (ENNReal.ofReal_le_ofReal cost)
  intro z hz out
  have test := keep z hz (fun h => out (Or.inl h))
  exact ⟨fun grid => follow grid hy hz (fun h => out (Or.inr h)) test,
    fun t ht => test.flat hl pt t (pad_at pe pad ht)⟩

end SquarePacking.Deficiency.WallEndpoints
