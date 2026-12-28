module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceHistory
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One physical exception for all ordinary observations -/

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

open scoped Interval

/-- A single exceptional set works for any subsequent selection of
rectangles. At a point between two readings, use the material path to
test membership in the earlier interval. -/
theorem observed_area {radius cost speed width : ℝ} {U : Set ℝ}
    (pair : TransversePair (f true).flow (f false).flow) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r) (size : |stride * v| ≤ radius)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y radius speed cost width U z) :
    ∃ Q : Set Point, MeasurableSet Q ∧
      volume Q ≤ Msh.history + ENNReal.ofReal (2 * (|stride * v| + 2 * cost)) *
        (∫⁻ t, lineFlux (returnVelocity P δ) t) ∧
      ∀ i ∈ Msh.timed, ∀ z ∈ rect L L, z ∉ Q →
        z.2 ∈ uIoc ((f false).flow.position z.1 (Msh.labelsAt i))
          ((f false).flow.position z.1 (Msh.labelsAt (i+1))) →
        (f true).flow.label z ∈ Msh.onSide i → high P .vertical p z = 1 := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let D := 2 * (|stride * v| + 2 * cost)
  let Q := fun i => missedStrip P .vertical p F G (Msh.intervals i) (c i) (c (i+1))
  refine ⟨⋃ i ∈ Msh.timed, Q i,
    MeasurableSet.biUnion Msh.timed.countable_toSet (fun _ _ => measurable_missed pair),?_,?_⟩
  · have pay (i) (hi : i ∈ Msh.timed) : volume (Q i) ≤
        (∫⁻ z, stepHistory P .vertical p F G (Msh.intervals i) (c i) (c (i+1)) z) +
          ENNReal.ofReal D * ∫⁻ z, leafFlux F G (c i) (c (i+1)) z := by
      apply missed_area pair
      intro z hz
      have diff : |Msh.heights (i + 1) - Msh.heights i| = |stride * v| := by
        rw [heights,Msh.nodes.timed hi,add_sub_cancel_left]
      have step := (test _ (Msh.retained i).1).2 _ (diff.trans_le size) z (board hz)
      simpa only [F,G,c,D,labelsAt,diff] using step.1
    apply ((measure_biUnion_finset_le ..).trans (Finset.sum_le_sum pay)).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_right
      (pair.leaf_flux_sum (separated_chain Msh.ordered Msh.timed)) _)
  intro i hi z hz clean between pred
  by_contra low
  apply clean
  refine mem_iUnion₂.mpr ⟨i,hi,hz,low,between,?_⟩
  change leafX F G (c i) (F.label z) ∈ (Msh.intervals i).run side at pred
  cases side
  · exact ⟨Icc_subset_Icc le_rfl hy.2 ((Msh.intervals i).below pred),Or.inl pred⟩
  exact ⟨Icc_subset_Icc hy.1 le_rfl ((Msh.intervals i).above pred),Or.inr pred⟩

/-- Locate the fine step containing a point in a longer observed
strip. The half-open convention works in both time directions. -/
theorem fine_strip (a : ℕ → ℝ) {u : ℝ} {i j : ℕ} (h : i ≤ j)
    (mem : u ∈ uIoc (a i) (a j)) : ∃ k ∈ Finset.Ico i j, u ∈ uIoc (a k) (a (k+1)) := by
  induction j,h using Nat.le_induction with
  | base => simp at mem
  | succ j h ih =>
    by_cases prev : u ∈ uIoc (a i) (a j)
    · obtain ⟨k,hk,loc⟩ := ih prev
      exact ⟨k,Finset.Ico_subset_Ico_right (by omega : j ≤ j + 1) hk,loc⟩
    refine ⟨j,Finset.mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩,?_⟩
    simp only [uIoc,mem_Ioc,min_lt_iff,le_max_iff] at mem prev ⊢
    grind

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
