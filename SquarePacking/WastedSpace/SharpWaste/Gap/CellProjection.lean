module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Data
public import SquarePacking.WastedSpace.SharpWaste.Gap.ProjectedLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Enlarging the projection to whole grid cells
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool}

variable {ι : Type} {S : Finset ι} {a t d : ι → ℝ}

def MeetsBox (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (j : Bool)
    (S : Finset ι) (a t d : ι → ℝ) (i : ↥(f j).grid) :=
  ∃ k ∈ S, ∃ u ∈ Icc s r, ∃ z ∈ closedStrip ((f j).large i) u,
    |z - a k| ≤ d k ∧ |u - t k| ≤ d k

/-- A single point of contact suffices to include the whole label
interval. Expand each observation box by one transported grid width
before projecting. -/
theorem cell_projection (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (px : 0 < x) (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (j : Bool)
    (S : Finset ι) (a t d : ι → ℝ) :
    ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ (∑ k ∈ S, ENNReal.ofReal (4 * (d k + (x ^ 2 + 1 / x ^ 3)))) +
        (∫⁻ u, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) u) ∧
      ∀ i, MeetsBox f j S a t d i → labels (x ^ 2) i.val ⊆ X := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨_,_,flow⟩ := packing_flow
  have reg := (flow _ hd hp hs (axis j)).1
  let F := (f j).flow
  obtain ⟨X,mX,cX,get⟩ := projected_boxes F reg (section_speed hd hp hs (axis j)) S a t
    (fun k => d k + (x ^ 2 + 1 / x ^ 3))
  refine ⟨X,mX,cX,?_⟩
  rintro i ⟨k,hk,u,hu,z,hz,hx,ht⟩ y hy
  have info := (f j).retained.tube i
  have width := ((f j).retained.retained i).2.2.1 u hu
  rw [cell_width] at width
  rw [closedStrip,info.left,info.right,info.pos] at hz
  have close : |F.position u y - z| ≤ x ^ 2 + 1 / x ^ 3 := by
    change F.position u (edge (x ^ 2) i.val) ≤ z ∧
      z ≤ F.position u (edge (x ^ 2) (i.val + 1)) at hz
    have lo := (F.strictMono_position u).monotone hy.1.le
    have hi := (F.strictMono_position u).monotone hy.2.le
    change |F.position u (edge (x ^ 2) (i.val + 1)) - F.position u (edge (x ^ 2) i.val) -
      x ^ 2| ≤ 1 / x ^ 3 at width
    rw [abs_le]
    constructor <;> linarith only [lo,hi,hz.1,hz.2,(abs_le.mp width).2]
  have mem := get k hk (F.position u y,u) ((abs_sub_le _ z _).trans
    ((add_le_add close hx).trans_eq (add_comm ..))) (ht.trans (le_add_of_nonneg_right
      (by positivity)))
  rwa [F.label_position] at mem

end SquarePacking.WastedSpace.SharpWaste.Gap
