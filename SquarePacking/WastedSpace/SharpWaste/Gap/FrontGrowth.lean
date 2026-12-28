module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrontSpeed
public import SquarePacking.WastedSpace.SharpWaste.Gap.FrontDelay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Growth in physical width on a whole block -/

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

/-- Cumulative arrivals which fail to appear as new width at the end
are covered by cumulative deletions, with all multiplicities included. -/
theorem arrivals_net (I : ℕ → Set ℝ) (meas : ∀ j, MeasurableSet (I j))
    (fin : volume (I 0) ≠ ∞) (g : ℕ) :
    (∑ j ∈ Finset.range g, volume (arrivals I j)) ≤
      volume (I g \ I 0) + ∑ j ∈ Finset.range g, volume (deletions I j) := by
  have mass (j : ℕ) : volume (arrivals I j) + volume (I j) =
      volume (deletions I j) + volume (I (j + 1)) := by
    unfold arrivals deletions
    rw [← measure_union disjoint_sdiff_left (meas j),
      ← measure_union disjoint_sdiff_left (meas (j + 1)),sdiff_union_self,sdiff_union_self,
      union_comm]
  have eq (n : ℕ) : (∑ j ∈ Finset.range n, volume (arrivals I j)) + volume (I 0) =
      (∑ j ∈ Finset.range n, volume (deletions I j)) + volume (I n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,add_right_comm,ih,add_assoc,
        add_comm (volume (I n)),mass,add_assoc]
  apply (ENNReal.add_le_add_iff_right fin).mp
  rw [eq,add_comm (volume (I g \ I 0)),add_assoc,
    ← measure_union disjoint_sdiff_left (meas 0),sdiff_union_self]
  exact add_le_add le_rfl (measure_mono subset_union_left)

namespace BandMesh

open scoped Interval

theorem initial_run (pair : TransversePair (f true).flow (f false).flow) (i : ℕ) :
    Msh.blockRun i 0 = (Msh.intervals i).run side := by
  ext z
  change carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt i) z ∈
    (Msh.intervals i).run side ↔ _
  rw [carryX,Function.comp_apply,pair.leaf_inverse]

theorem paid_withdrawals (pair : TransversePair (f true).flow (f false).flow)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (growth : i ∈ Msh.growth) :
    ENNReal.ofReal (1 - cos p) * Msh.withdrawals i ≤ Msh.blockError i := by
  unfold withdrawals blockError
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have step := Msh.nodes.growth_all growth
    (((Msh.nodes.whole_block hi).2 k (Finset.mem_range.mp hk)).2.2)
  have shift := pair.transport_cost (Msh.firstLabel (i+k)) (Msh.labelsAt (i+k))
    (deletions Msh.onSide (i+k))
  apply (mul_le_mul_right ((Msh.withdrawal_width pair hi (Finset.mem_range.mp hk)).trans
    shift) _).trans
  rw [mul_add]
  exact add_le_add ((Msh.drop_paid pair step).le.trans (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (Msh.mesh.step _).tolerance))) le_rfl

/-- Compare the elapsed time to arrivals measured back at the first leaf.
The factor two is the uniform upper bound for the leaf mass density. -/
theorem arrival_lower (pair : TransversePair (f true).flow (f false).flow)
    (pk : 0 < stride) (pd : 0 < d) (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i k : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (growth : i ∈ Msh.growth) (hk : k < g) :
    ENNReal.ofReal (1 / (d : ℝ)) ≤
      2 * (ENNReal.ofReal (1 - cos p) * volume (arrivals (Msh.blockRun i) k)) +
        Msh.speedError (i + k) := by
  let s := Msh.mesh.step (i + k)
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have tick := (Msh.nodes.whole_block hi).2 k hk
  have reg := (Msh.ordinary (Msh.nodes.growth_all growth tick.2.2)).2.2
  have time : ENNReal.ofReal (1 / (d : ℝ)) ≤
      ENNReal.ofReal s.gain + ENNReal.ofReal (s.cost + s.error) := by
    rw [← ENNReal.ofReal_add s.positive (add_nonneg s.nonneg s.tolerance)]
    apply ENNReal.ofReal_le_ofReal
    have le := (abs_le.mp (s.phase 0 reg)).1
    push_cast at frac le
    linarith only [frac,le,s.nonneg,s.deleted]
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  have flip : leafFlux F G (c (i+k)) (c i) = leafFlux F G (c i) (c (i+k)) := by
    funext z
    rw [leafFlux,leafFlux,stepFlux,stepFlux,uIoc_comm]
  have shift := pair.transport_cost (c (i+k)) (c i) (arrivals Msh.onSide (i+k))
  rw [flip] at shift
  have gain := (Msh.timed_gain pair flux tick.1).symm.le.trans (mul_le_mul_right
    (shift.trans (add_le_add (Msh.arrival_mass pair i k).2 le_rfl)) _)
  rw [mul_add,mul_left_comm _ 2] at gain
  apply (time.trans (add_le_add gain le_rfl)).trans_eq
  rw [speedError,Msh.block_start hi hk,add_right_comm,add_assoc]

/-- Total growth has a linear lower bound, before any restrictions on
the window positions. No choice of advancing edge is required. -/
theorem net_growth (pair : TransversePair (f true).flow (f false).flow)
    (pk : 0 < stride) (pd : 0 < d) (len : b = g / (d : ℝ))
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (growth : i ∈ Msh.growth) :
    ENNReal.ofReal b ≤
      2 * (ENNReal.ofReal (1 - cos p) * volume (Msh.blockRun i g \ Msh.blockRun i 0)) +
        3 * Msh.blockError i := by
  let K := ENNReal.ofReal (1 - cos p)
  have fin : volume (Msh.blockRun i 0) ≠ ∞ := by
    rw [Msh.initial_run pair]
    cases side
    · exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Msh.intervals _).below)
    exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Msh.intervals _).above)
  have net := arrivals_net (Msh.blockRun i)
    (fun _ => ((Msh.intervals _).pull_interval pair _ _ _).measurableSet) fin g
  have gain := Finset.sum_le_sum (s := Finset.range g) fun _ hk =>
    Msh.arrival_lower pair pk pd flux hi growth (Finset.mem_range.mp hk)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_one,← len,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at gain
  have net' := mul_le_mul_right net K
  rw [mul_add] at net'
  apply (gain.trans (add_le_add (mul_le_mul_right
    (net'.trans (add_le_add le_rfl (Msh.paid_withdrawals pair hi growth))) _) le_rfl)).trans_eq
  change 2 * (K * volume _ + Msh.blockError i) + Msh.blockError i = _
  rw [mul_add,add_assoc,show (3 : ℝ≥0∞) = 2 + 1 by norm_num,add_mul,one_mul]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
