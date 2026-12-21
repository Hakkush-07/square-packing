module

public import SquarePacking.Finite.SixDeletions.GridMeasure
public import SquarePacking.Finite.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed trapezoids in physical and intrinsic coordinates

Intervals in the integration variable are open at the lower end. Their
widths can be negative, including at just one endpoint. Only the positive
part needs to fit in the section.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Replay

/-- Algebraic input to the real-arithmetic checks. The direction pair is
the first unit edge, before taking any board symmetry. -/
structure Pose where
  center : Point
  c : ℝ
  s : ℝ

def read (q : UnitSquare) : Pose := ⟨q.center, Real.cos q.angle, Real.sin q.angle⟩

def Pose.coords (r : Pose) (p : Point) : Point :=
  ((p.1 - r.center.1) * r.c + (p.2 - r.center.2) * r.s,
   -(p.1 - r.center.1) * r.s + (p.2 - r.center.2) * r.c)

def Pose.tile (r : Pose) : Set Point :=
  r.coords ⁻¹' (Icc (-(1/2)) (1/2) ×ˢ Icc (-(1/2)) (1/2))

def Pose.legal (r : Pose) (k : ℝ) : Prop :=
  r.s ^ 2 + r.c ^ 2 = 1 ∧ r.tile ⊆ rect k k

theorem legal_read {q : UnitSquare} {k : ℝ} (fit : q.closedTile ⊆ rect k k) :
    (read q).legal k := ⟨Real.sin_sq_add_cos_sq _, fit⟩

/-- The two possible orders of the physical axes or the two tile axes.
Reversing a height just reverses the list of endpoints. -/
def frame (q : Pose) (intrinsic swap : Bool) (p : Point) : Point :=
  let z := if intrinsic then q.coords p else p
  if swap then z.swap else z

def Traps (q : Pose) (S : Set Point) (v : ℝ) : Prop :=
  ∃ (intrinsic swap : Bool) (n : ℕ) (R : Fin n → Strip),
    Pairwise (fun i j => Disjoint (Ioc (R i).a (R i).b) (Ioc (R j).a (R j).b)) ∧
    (∀ i, (R i).fits (frame q intrinsic swap '' S)) ∧ v ≤ ∑ i, (R i).area

private theorem frame_info (q : UnitSquare) (u v : Bool) :
    MeasurePreserving (frame (read q) u v) volume volume ∧ Continuous (frame (read q) u v) ∧
    Function.Injective (frame (read q) u v) := by
  have mp : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
    Measure.measurePreserving_swap
  have h : Continuous q.coord := by unfold UnitSquare.coord; fun_prop
  cases u <;> cases v
  · exact ⟨MeasurePreserving.id _, continuous_id, Function.injective_id⟩
  · exact ⟨mp, continuous_swap, Prod.swap_injective⟩
  · exact ⟨q.measurePreserving_coord, h, q.coord_injective⟩
  · exact ⟨mp.comp q.measurePreserving_coord, continuous_swap.comp h,
      Prod.swap_injective.comp q.coord_injective⟩

theorem Traps.bound {q : UnitSquare} {S : Set Point} {v : ℝ} (h : Traps (read q) S v)
    (hc : IsCompact S) : v ≤ volume.real S := by
  obtain ⟨u, w, n, R, disj, fit, sum⟩ := h
  obtain ⟨mp, cont, inj⟩ := frame_info q u w
  let T := frame (read q) u w '' S
  have ct : IsCompact T := hc.image cont
  have total : volume T = volume S := by
    rw [← mp.measure_preimage ct.measurableSet.nullMeasurableSet, preimage_image_eq _ inj]
  apply sum.trans
  simpa only [measureReal_def, total] using Strip.sum_bound ct R disj fit

end Replay

end SquarePacking.Finite.SixDeletions
