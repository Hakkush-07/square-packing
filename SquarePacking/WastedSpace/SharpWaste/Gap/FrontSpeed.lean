module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceAllowance
public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockWithdrawals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging physical gains in the initial coordinates of each block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

/-- A single charge per step for all tests of the block's speed. -/
def speedError (j : ℕ) :=
  ENNReal.ofReal ((Msh.mesh.step j).cost + (Msh.mesh.step j).error) +
    ENNReal.ofReal (1 - cos p) * ∫⁻ z, leafFlux (f true).flow (f false).flow
      (Msh.firstLabel j) (Msh.labelsAt j) z

def blockError (i : ℕ) := ∑ k ∈ Finset.range g, Msh.speedError (i + k)

theorem total_block_error (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pb : 0 < b)
    (pg : 0 < g) (pk : 0 < stride) (pd : 0 < d) (sb : b ≤ 1)
    (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2) :
    (∑ i ∈ Msh.nodes.wholeStarts, Msh.blockError i) ≤
      ENNReal.ofReal (8 * b ^ 3 * (a / x ^ 12 * (2 * S * x ^ 24))) +
      ENNReal.ofReal (1 - cos p) * (g * ∫⁻ t, lineFlux (returnVelocity P δ) t) := by
  apply (Msh.nodes.whole_sum (Finset.Subset.refl _) Msh.speedError).trans
  unfold speedError
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (Msh.timed_charge px pa ps pb pk pd sb fine half)
    (mul_le_mul_right (origin_flux pair Msh.nodes Msh.grid_order pg) _)

theorem arrival_mass (pair : TransversePair (f true).flow (f false).flow) (i k : ℕ) :
    let W := volume (arrivals (Msh.blockRun i) k)
    let V := ∫⁻ z in arrivals Msh.onSide (i + k),
      leafJac (f true).flow (f false).flow (Msh.labelsAt i) z
    W ≤ V ∧ V ≤ 2 * W := by
  have mi (t) : MeasurableSet (Msh.blockRun i t) :=
    ((Msh.intervals _).pull_interval pair _ _ _).measurableSet
  have ma := (mi (k + 1)).diff (mi k)
  have eq : leafX (f true).flow (f false).flow (Msh.labelsAt i) ⁻¹' arrivals (Msh.blockRun i) k =
      arrivals Msh.onSide (i + k) := by
    have h : TransversePair (f (!false)).flow (f false).flow := pair
    change leafX (f (!false)).flow (f false).flow (Msh.labelsAt i) ⁻¹' _ = _
    ext z
    simp only [mem_preimage,arrivals,Set.mem_sdiff,blockRun,Snapshot.pull,carryX,
      Function.comp_apply,h.leaf_label,onSide,Snapshot.labels,Nat.add_assoc]
  have bound := And.intro (pair.mass_bounds (Msh.labelsAt i) ma pair.symm.slow).1
    (pair.mass_upper (Msh.labelsAt i) ma)
  unfold arrivals at eq
  rw [leafMass,eq] at bound
  exact bound

theorem timed_gain (pair : TransversePair (f true).flow (f false).flow)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞) {j : ℕ} (hj : j ∈ Msh.timed) :
    ENNReal.ofReal (1 - cos p) * (∫⁻ z in arrivals Msh.onSide j,
      leafJac (f true).flow (f false).flow (Msh.labelsAt j) z) =
        ENNReal.ofReal (Msh.mesh.step j).gain := by
  apply Msh.gain_eq pair
  exact ne_top_of_le_ne_top flux ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans
    (pair.leaf_flux_sum (separated_chain Msh.ordered Msh.timed)))

theorem arrival_speed (pair : TransversePair (f true).flow (f false).flow)
    (pk : 0 < stride) (pd : 0 < d) (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i k : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (hk : k < g) :
    ENNReal.ofReal (1 - cos p) * volume (arrivals (Msh.blockRun i) k) ≤
      ENNReal.ofReal (1 / (d : ℝ)) + Msh.speedError (i + k) := by
  let s := Msh.mesh.step (i + k)
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have time : s.duration ≤ 1 / (d : ℝ) := by
    unfold Step.duration
    split
    · exact frac.le
    positivity
  have shift := pair.transport_cost (Msh.labelsAt i) (Msh.labelsAt (i+k))
    (arrivals Msh.onSide (i+k))
  apply (mul_le_mul_right ((Msh.arrival_mass pair i k).1.trans shift) _).trans
  rw [mul_add,Msh.timed_gain pair flux ((Msh.nodes.whole_block hi).2 k hk).1,
    speedError,Msh.block_start hi hk,← add_assoc]
  apply add_le_add_left
  rw [← ENNReal.ofReal_add (by positivity) (add_nonneg s.nonneg s.tolerance)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [time,s.gain_le (by positivity)])

theorem block_speed (pair : TransversePair (f true).flow (f false).flow)
    (pk : 0 < stride) (pd : 0 < d) (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts)
    (cheap : Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128)) (A : Finset ℕ)
    (sub : A ⊆ Finset.range g) :
    ENNReal.ofReal (1 - cos p) * (∑ k ∈ A, volume (arrivals (Msh.blockRun i) k)) ≤
      ENNReal.ofReal (A.card / (d : ℝ) + b ^ 2 / 128) := by
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum fun _ hk =>
    Msh.arrival_speed pair pk pd flux hi (Finset.mem_range.mp (sub hk))).trans
  rw [Finset.sum_add_distrib,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl ((Finset.sum_le_sum_of_subset sub).trans cheap)


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
