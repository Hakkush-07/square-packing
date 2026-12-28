module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common covering grid on all subsequences of the observed mesh -/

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

open CoverGrid

namespace BandMesh


variable {V C radius width speed pad W span : ℝ} {U : Set ℝ}
    {n' k' : ℕ} {a : ℕ → ℕ}

theorem tick_separation {i j : ℕ} (lt : i < j) (last : j ≤ Msh.nodes.m) :
    |stride * v| ≤ |Msh.heights j - Msh.heights i| := by
  have strict : Msh.nodes.node i < Msh.nodes.node j :=
    Msh.nodes.strict (lt.le.trans last) last lt
  have up : (Msh.nodes.node i : ℝ) + 1 ≤ Msh.nodes.node j := by exact_mod_cast strict
  unfold heights NodeChain.heights
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul (_ - _) (stride * v)]
  exact le_mul_of_one_le_left (abs_nonneg _)
    ((show 1 ≤ (Msh.nodes.node j : ℝ) - Msh.nodes.node i by linarith).trans (le_abs_self _))

theorem grid_height (hy : y ∈ Icc 0 L) (na : 0 ≤ speed)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ speed)
    {t' : ℝ} (ht : t' ∈ Icc 0 L) (i j : ℕ) :
    height (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) t' ≤ u - l + 2 * (speed * L) := by
  have gv (z) : |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ speed := by
    simpa only [TransportDirection.sectionVelocity,abs_neg,Prod.swap_swap] using slow z.swap
  exact band_height na gv hy
    (fun i => ((Msh.nodes.sample (D := fun z => bandWidths P (f false).flow false p y z)
      Msh.sample).1 i).1) ht i j

theorem grid_fit (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ speed)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y radius V C width U z)
    (scale : Size L speed pad W radius C V |stride * v| span k') (band : u - l ≤ span)
    (order : Monotone a) (strict : StrictMonoOn a (Iic n')) (last : a n' ≤ Msh.nodes.m) :
    CoverGrid.Fits (f false).flow L speed pad W (|stride * v| / 4) k' n'
      (Msh.labelsAt ∘ a) := by
  refine ⟨scale.positive,scale.long,scale.speed,scale.tall,scale.pad,scale.distance,scale.apart,
    Msh.ordered.imp (fun up => up.comp order) (fun down => down.comp_monotone order),
    fun z hz i _ => (Msh.retained (a i)).2.1 _ hz,?_,?_⟩
  · intro z hz i hi
    have far := Msh.tick_separation (strict (Nat.le_of_lt hi) hi (Nat.lt_succ_self i))
      ((order hi).trans last)
    exact spaced pair (test _ (Msh.retained _).1) (board hz)
      (by linarith [scale.distance]) scale.near scale.cost far
  intro z hz i _
  have bound := Msh.grid_height hy scale.speed slow hz (a i) (a (i + 1))
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (bound.trans (add_le_add_left band _)) _) scale.speed)
    (by norm_num : (0 : ℝ) ≤ 4)) _) scale.room

theorem grid_edges (hy : y ∈ Icc 0 L) (na : 0 ≤ speed)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ speed)
    (order : Monotone a) {q' : ℝ} (hq : q' ∈ Icc 0 L) (pad : ℝ) (n' : ℕ) :
    (∑ i ∈ Finset.range n', edge (f false).flow speed pad (Msh.labelsAt (a i))
      (Msh.labelsAt (a (i + 1))) q') ≤
      2 * (speed * (u - l + 2 * (speed * L) + n' * (4 * pad))) := by
  have seq := Msh.ordered.imp (fun up => up.comp order) (fun down => down.comp_monotone order)
  have bound := total_edge (G := (f false).flow) seq speed pad q' n'
  exact bound.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (Msh.grid_height hy na slow hq (a 0) (a n')) _) na) (by norm_num))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
