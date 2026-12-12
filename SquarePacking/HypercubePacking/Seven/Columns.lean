module

public import SquarePacking.HypercubePacking.Seven.Induction
public import SquarePacking.HypercubePacking.Seven.Quadratic
public import SquarePacking.HypercubePacking.Seven.Spectral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-! # Combining the two estimates on an ordered column -/

public section
noncomputable section
open Finset Real

namespace SquarePacking.HypercubePacking.Seven

private theorem loss_bound (allocation : AllocationTest) (simplex : SimplexTest)
    {x : Vec} (C : Complement x) (hs : Antitone x) (hm : x 0 ^ 2 ≤ 5 / 6) :
    2 * ((∑ i, x i) - 1) ≤ C.loss := by
  obtain ⟨M, hc, h⟩ := C.spectral 0 hm
  rcases simplex x C.nonneg C.norm hs hm M hc with hq | hg
  · exact hq.trans h
  · linarith only [hg, C.quadratic_le allocation]

/-- Sort the absolute values in the selected column by permuting rows.
The score is unchanged, even if the largest entry occurs more than once. -/
theorem small_of_tests (allocation : AllocationTest) (simplex : SimplexTest) : SmallCase := by
  intro U hU j h
  let σ := Tuple.sortDesc (fun i => |U i j|)
  let V : Axis → Vec := fun i => U (σ i)
  have hv : Orthogonal V := by
    intro i k
    simpa only [σ.injective.eq_iff] using hU (σ i) (σ k)
  have hscore : score V j = score U j :=
    Equiv.sum_comp σ (fun i => |U i j| * (2 - width U i))
  rw [← hscore]
  obtain ⟨C, e⟩ := complement_exists hv j
  have hs : Antitone (fun i => |V i j|) := Tuple.antitone_sortDesc (fun i => |U i j|)
  have hm : |V 0 j| ^ 2 ≤ 5 / 6 := by rw [sq_abs]; exact h (σ 0)
  linarith only [loss_bound allocation simplex C hs hm, e]

end SquarePacking.HypercubePacking.Seven
