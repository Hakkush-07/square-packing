module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact height accounting for all missing blocks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)


namespace BandMesh

def gaps := Finset.range Msh.nodes.m \ Msh.timed

theorem gap_count : Msh.gaps.card ≤ Msh.missing.card := Msh.nodes.gaps

/-- The elapsed time between the first and last retained nodes is no
more than the whole grid. Each ordinary step accounts for one tick. -/
theorem gap_height :
    (∑ i ∈ Msh.gaps, |Msh.heights (i + 1) - Msh.heights i|) ≤
      g * |stride * v| * Msh.missing.card := by
  let C := Msh.nodes
  let f := fun i => |Msh.heights (i + 1) - Msh.heights i|
  have total : ∑ i ∈ Finset.range C.m, f i ≤ (Msh.blocks * (g : ℝ)) * |stride * v| := by
    have diff (i) : f i = ((C.node (i + 1) : ℝ) - C.node i) * |stride * v| := by
      dsimp only [f,heights,NodeChain.heights,C]
      rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (C.mono (Nat.le_succ i))))]
    simp_rw [diff]
    rw [← Finset.sum_mul,Finset.sum_range_sub (fun i => (C.node i : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast node_range (C.mem C.m))
  have sub : Msh.timed ⊆ Finset.range C.m := Finset.filter_subset ..
  have regular : (∑ i ∈ Msh.timed, f i) =
      ((Msh.blocks - (Msh.missing.card : ℝ)) * g) * |stride * v| := by
    have step (i) (hi : i ∈ Msh.timed) : f i = |stride * v| := by
      dsimp only [f,heights]
      rw [Msh.nodes.timed hi,add_sub_cancel_left]
    rw [Finset.sum_congr rfl step,Finset.sum_const,nsmul_eq_mul,timed,
      Msh.nodes.blocks Msh.sub,Nat.cast_mul,Nat.cast_sub
        ((Finset.card_le_card Msh.sub).trans_eq (Finset.card_range _))]
  rw [← Finset.sum_sdiff sub,regular] at total
  change ∑ i ∈ Finset.range C.m \ Msh.timed, f i ≤ _
  linarith only [total]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
