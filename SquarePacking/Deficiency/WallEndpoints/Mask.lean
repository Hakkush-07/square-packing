module

public import SquarePacking.Deficiency.PhysicalWindows.Sampling
public import SquarePacking.WastedSpace.SharpWaste.Spans.DirectionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exclusion for the enlarged long grids

A retained enlargement has its own flat label. Its section at the
test time is too narrow to meet a point satisfying no crossing. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Spans

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W Y e α l r U : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection} {z : Point}
    {I J' : Finset ℤ} {V : ↥I → Tube P.pinwheelCompletion δ}
    {H : ↥J' → Tube P.pinwheelCompletion δ}

theorem outside {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    (G : Grid F r W U Y e α β K J A ρ ξ D h γ I V)
    (width : W + 2 * U + β ≤ Y / e) (time : z.2 ∈ Icc l r)
    (pad : Icc (z.2 - 10 * Y / e) (z.2 + 10 * Y / e) ⊆ Icc l r)
    (away : ∀ p ∈ box z (Y / e), ¬phaseFlat P.pinwheelCompletion d Y e α (d.physical p))
    (i : ↥I) :
    z.1 ∉ Icc ((V i).F.position z.2 ((V i).a - 2 * U)) ((V i).F.position z.2 (V i).b) := by
  rw [(G.tube i).pos, (G.tube i).left, (G.tube i).right]
  intro mem
  obtain ⟨_, _, bnd, x, hx, flat⟩ := G.enlarged i
  apply away (F.position z.2 x, z.2) _ (flat _ pad)
  have mono := (F.strictMono_position z.2).monotone
  have dist : |F.position z.2 x - z.1| ≤ Y / e := by
    rw [abs_le]
    constructor <;> linarith only [width, (abs_le.mp (bnd _ time)).2, cell_width W i.val,
      mem.1, mem.2, mono hx.1, mono hx.2]
  exact mem_box_iff.mpr ⟨dist, by simpa using (abs_nonneg _).trans dist⟩

theorem free_of_separated {F : Flows P.pinwheelCompletion δ l}
    (v : Grid (F .vertical) r W U Y e α β K J A ρ ξ D h γ I V)
    (u : Grid (F .horizontal) r W U Y e α β K J A ρ ξ D h γ J' H)
    (width : W + 2 * U + β ≤ Y / e) (py : 0 < Y) (pe : 0 < e)
    (pad : Icc (z.2 - 10 * Y / e) (z.2 + 10 * Y / e) ⊆ Icc l r)
    (away : ∀ p ∈ box z (Y / e), ¬phaseFlat P.pinwheelCompletion d Y e α (d.physical p)) :
    free (Sum.elim V H) l r U d z := by
  have time := pad (show z.2 ∈ Icc (z.2 - 10 * Y / e) (z.2 + 10 * Y / e) from
    ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩)
  refine ⟨time, ?_⟩
  rintro (i | i) axis mem
  · rw [Sum.elim_inl, (v.tube i).axis] at axis
    subst d
    exact outside v width time pad away i (Ioo_subset_Icc_self mem)
  rw [Sum.elim_inr, (u.tube i).axis] at axis
  subst d
  exact outside u width time pad away i (Ioo_subset_Icc_self mem)

end SquarePacking.Deficiency.WallEndpoints
