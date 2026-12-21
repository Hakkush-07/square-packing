module

public import SquarePacking.Finite.SixDeletions.Reduction
public import SquarePacking.Finite.SixDeletions.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The arithmetic interface to signed chord replays

The eight weights are common to every retained term. Zero weights allow
a triangle at each tilt. Widths and trapezoids below are real arithmetic
on the given pose. No estimate on a measure is assumed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Replay
open Layout

abbrev Values := Fin 8 → ℝ

structure Mix where
  weight : Values
  nonneg : ∀ i, 0 ≤ weight i
  unit : ∑ i, weight i = 1

def Mix.eval (m : Mix) (v : Values) := ∑ i, m.weight i * v i

theorem Mix.add (m : Mix) (a b : Values) :
    m.eval (fun i => a i + b i) = m.eval a + m.eval b := by
  simp only [eval, mul_add, Finset.sum_add_distrib]

theorem Mix.const (m : Mix) (c : ℝ) : m.eval (fun _ => c) = c := by
  rw [eval, ← Finset.sum_mul, m.unit, one_mul]

/-- A certificate may ignore vertices with zero barycentric weight. -/
theorem Mix.lower (m : Mix) {a : Values} {t : ℝ}
    (h : ∀ i, 0 < m.weight i → t ≤ a i) : t ≤ m.eval a := by
  calc
    t = m.eval (fun _ => t) := (m.const t).symm
    _ ≤ m.eval a := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (m.nonneg i).eq_or_lt with z | p
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (h i p) p.le

/-- A line replay supplies a clipped interval on each elementary segment.
The half-open interval is empty at zero credit, also on missed segments.
The parameter runs from zero to one even for the twentieth grid. -/
def Lengths (P J : ℕ) (A : Grid) (S : Set Point) (cost : ℝ) : Prop :=
  ∃ l u : ℕ → ℕ → ℝ,
    (∀ p < P, ∀ j < J, Ioc (l p j) (u p j) ⊆ part S p j) ∧
    cost ≤ ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range J, (A p j : ℝ) * (u p j - l p j)

theorem Lengths.bound {P J : ℕ} {A : Grid} {S : Set Point} {v : ℝ} (h : Lengths P J A S v) :
    v ≤ score P J A S := by
  obtain ⟨l, u, sub, low⟩ := h
  refine low.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have fin : volume (part S p j) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_lt_top.ne
  refine le_trans ?_ (measureReal_mono (sub p (Finset.mem_range.mp hp) j
    (Finset.mem_range.mp hj)) fin)
  rw [Real.volume_real_Ioc]
  exact le_max_left ..

def LinesAt (P J U V : ℕ) (A B : Grid) (S : Set Point) (v : ℝ) : Prop :=
  ∃ x y, Lengths P J A S x ∧ Lengths U V B (flip S) y ∧ v ≤ x + y

theorem LinesAt.bound {P J U V : ℕ} {A B : Grid} {S : Set Point} {v : ℝ}
    (h : LinesAt P J U V A B S v) : v ≤ score P J A S + score U V B (flip S) := by
  obtain ⟨_, _, h₁, h₂, le⟩ := h
  exact le.trans (add_le_add h₁.bound h₂.bound)

def insetX : Set Point := Prod.fst ⁻¹' (Icc 5.8 (15 - 5.8) : Set ℝ)
def insetY : Set Point := Prod.snd ⁻¹' (Icc 5.8 (15 - 5.8) : Set ℝ)

/-- The alternative in refit.cpp uses both marginals, debiting the unit
area once. A single marginal is used only when the other wall is clear. -/
def PatchAt (r : Pose) (v : ℝ) : Prop :=
  Traps r (r.tile ∩ patch 15 15) v ∨
    ∃ x y, Traps r (r.tile ∩ insetX) x ∧ Traps r (r.tile ∩ insetY) y ∧ v ≤ x + y - 1

theorem PatchAt.bound {q : UnitSquare} {v : ℝ} (h : PatchAt (read q) v) :
    v ≤ volume.real (q.closedTile ∩ patch 15 15) := by
  rcases h with h | ⟨x, y, hx, hy, le⟩
  · exact h.bound (q.isCompact_closedTile.inter_right (isClosed_Icc.prod isClosed_Icc))
  have cx := q.isCompact_closedTile.inter_right
    (show IsClosed insetX from isClosed_Icc.preimage continuous_fst)
  have cy := q.isCompact_closedTile.inter_right
    (show IsClosed insetY from isClosed_Icc.preimage continuous_snd)
  have eq : (q.closedTile ∩ insetX) ∩ (q.closedTile ∩ insetY) = q.closedTile ∩ patch 15 15 := by
    ext p
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
  have add := measureReal_union_add_inter (μ := volume) cy.measurableSet
    cx.measure_lt_top.ne cy.measure_lt_top.ne
  have up := measureReal_mono (union_subset (inter_subset_left (t := insetX))
    (inter_subset_left (t := insetY))) (q.isCompact_closedTile.measure_lt_top (μ := volume)).ne
  rw [eq] at add
  have cost : volume.real q.closedTile = 1 := by simp [measureReal_def]
  have lx : x ≤ volume.real (q.closedTile ∩ insetX) := hx.bound cx
  have ly : y ≤ volume.real (q.closedTile ∩ insetY) := hy.bound cy
  linarith only [add, up, cost, le, lx, ly]

def Box (r : Pose) (P J U V : ℕ) (A B : Grid) (target : ℝ) : Prop :=
  ∃ (m : Mix) (lines areas : Values),
    LinesAt P J U V A B r.tile (m.eval lines) ∧ PatchAt r (m.eval areas / scale) ∧
    ∀ i, 0 < m.weight i → target ≤ lines i + areas i

theorem Box.bound {q : UnitSquare} {P J U V : ℕ} {A B : Grid} {target : ℝ}
    (h : Box (read q) P J U V A B target) :
    target ≤ score P J A q.closedTile + score U V B (flip q.closedTile) +
      scale * volume.real (q.closedTile ∩ patch 15 15) := by
  obtain ⟨m, lines, areas, hl, ha, low⟩ := h
  have area := (div_le_iff₀ (by norm_num [scale] : (0 : ℝ) < scale)).mp ha.bound
  rw [mul_comm] at area
  refine (m.lower (a := fun i => lines i + areas i) low).trans ?_
  rw [m.add]
  exact add_le_add hl.bound area

/-- The two polynomial domains checked by the external replays. The
deep-wall restriction is strict, so cap-only leaves need no witnesses. -/
structure Local (D : Data) : Prop where
  corner : ∀ r : Pose, r.reduced → r.legal 15 → r.center ∈ Icc 0.5 6.8 ×ˢ Icc 0.5 6.8 →
    Box r 76 76 76 76 D.corner D.corner cornerTarget
  wall : ∀ r : Pose, r.reduced → r.legal 15 → r.center ∈ Icc 7 8 ×ˢ Icc 0.5 6.5 →
    (∃ p ∈ r.tile, p.2 < 5.8 - 1 / 40) → Box r 59 90 91 58 D.along D.across scale

theorem Local.poses {D : Data} (h : Local D) (layout : D.Checked) : PoseChecks D.refs where
  corner q fit center := by
    obtain ⟨r, reduced, sub, pos, eq⟩ := reduce_corner D fit center
    rw [← eq, D.corner_real r.isClosed_closedTile.measurableSet]
    exact (h.corner _ reduced (legal_read sub) pos).bound
  wall q fit high deep := by
    obtain ⟨r, reduced, sub, pos, low, eq⟩ := reduce_wall layout fit high deep
    rw [← eq, D.wall_real r.isClosed_closedTile.measurableSet]
    exact (h.wall _ reduced (legal_read sub) pos low).bound

theorem uniform {A : Grid} {D : Data} (seed : totalsCheck A = true)
    (layout : D.check = true) (localTests : Local D) : Uniform :=
  uniform_of_check seed layout (localTests.poses (Data.checked_of_check layout).1)

end Replay

end SquarePacking.Finite.SixDeletions
