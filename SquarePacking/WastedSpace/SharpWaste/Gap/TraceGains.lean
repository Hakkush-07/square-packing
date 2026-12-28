module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceObserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for backward inclusion in the final physical coordinates -/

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

/-- Gains are measured at the start of each fine step. The flux term
moves the charge to the final coordinates, once per step. -/
def incoming (i j : ℕ) :=
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  ∑ u ∈ Finset.Ico i j, ((∫⁻ z in arrivals Msh.onSide u, leafJac F G (c u) z) +
    ∫⁻ z, leafFlux F G (c u) (c (u+1)) z)

theorem incoming_bound (pair : TransversePair (f true).flow (f false).flow)
    {i j : ℕ} (ij : i ≤ j) :
    (∫⁻ z in Msh.onSide j \ Msh.onSide i,
      leafJac (f true).flow (f false).flow (Msh.labelsAt j) z) ≤ Msh.incoming i j := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have sub : Msh.onSide (j+1) \ Msh.onSide i ⊆
        (Msh.onSide j \ Msh.onSide i) ∪ arrivals Msh.onSide j := by
      rintro z ⟨hz,out⟩
      by_cases prev : z ∈ Msh.onSide j
      · exact Or.inl ⟨prev,out⟩
      exact Or.inr ⟨hz,prev⟩
    have flip : leafFlux F G (c (j+1)) (c j) = leafFlux F G (c j) (c (j+1)) := by
      funext z
      rw [leafFlux,leafFlux,stepFlux,stepFlux,uIoc_comm]
    apply (pair.transport_cost (c (j+1)) (c j) _).trans
    rw [flip]
    have step := ((lintegral_mono_set (f := leafJac F G (c j)) sub).trans
      (lintegral_union_le ..)).trans (add_le_add ih le_rfl)
    unfold incoming
    rw [Finset.sum_Ico_succ_top h,← add_assoc]
    exact add_le_add step le_rfl

/-- Width newly present at the final observation, measured there. -/
theorem incoming_width (pair : TransversePair (f true).flow (f false).flow)
    {i j : ℕ} (ij : i ≤ j) :
    volume ((Msh.intervals j).run side \
      (Msh.intervals i).pull (f true).flow (f false).flow (Msh.labelsAt j) (Msh.labelsAt i)
        side) ≤ Msh.incoming i j := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let A := (Msh.intervals j).run side
  let B := (Msh.intervals i).pull F G (c j) (c i) side
  have interval : OrdConnected B := (Msh.intervals i).pull_interval pair _ _ side
  have meas : MeasurableSet (A \ B) :=
    ((Msh.intervals j).interval side).measurableSet.diff interval.measurableSet
  apply (pair.mass_bounds (c j) meas pair.symm.slow).1.trans
  have eq : leafX F G (c j) ⁻¹' (A \ B) = Msh.onSide j \ Msh.onSide i := by
    ext t
    simp only [mem_preimage,A,B,Set.mem_sdiff,Snapshot.pull,carryX,Function.comp_apply,
      pair.leaf_label,onSide,Snapshot.labels,F,G,c]
    rfl
  rw [leafMass,eq]
  exact Msh.incoming_bound pair ij

/-- An end point with a deeper margin than all the intervening
arrivals is predicted high at every earlier sample in the interval. -/
theorem backward_label (pair : TransversePair (f true).flow (f false).flow)
    {i j : ℕ} (ij : i ≤ j) {m z : ℝ}
    (small : Msh.incoming i j < ENNReal.ofReal m)
    (inside :
      let u := leafX (f true).flow (f false).flow (Msh.labelsAt j) z
      Icc (u - m) (u + m) ⊆ (Msh.intervals j).run side) :
    z ∈ Msh.onSide i := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let A := (Msh.intervals j).run side
  let B := (Msh.intervals i).pull F G (c j) (c i) side
  have interval : OrdConnected B := (Msh.intervals i).pull_interval pair _ _ side
  have loss : volume (A \ B) < ENNReal.ofReal m := (Msh.incoming_width pair ij).trans_lt small
  have mem := core (A := A) inside interval loss
  change carryX F G (c j) (c i) (leafX F G (c j) z) ∈ (Msh.intervals i).run side at mem
  rw [carryX,Function.comp_apply,pair.leaf_label] at mem
  exact mem

/-- The same exceptional area suffices for every observed portion
of every block. The charge only uses the gains since the chosen
starting index, so this also applies to a terminal portion. -/
theorem backward_area {radius cost speed width : ℝ} {U : Set ℝ}
    (pair : TransversePair (f true).flow (f false).flow) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r) (size : |stride * v| ≤ radius)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y radius speed cost width U z) :
    ∃ Q : Set Point, MeasurableSet Q ∧
      volume Q ≤ Msh.history + ENNReal.ofReal (2 * (|stride * v| + 2 * cost)) *
        (∫⁻ t, lineFlux (returnVelocity P δ) t) ∧
      ∀ i j : ℕ, i ≤ j → Finset.Ico i j ⊆ Msh.timed →
        ∀ m : ℝ, Msh.incoming i j < ENNReal.ofReal m →
        ∀ z ∈ rect L L, z ∉ Q →
          z.2 ∈ uIoc ((f false).flow.position z.1 (Msh.labelsAt i))
            ((f false).flow.position z.1 (Msh.labelsAt j)) →
          let u := leafX (f true).flow (f false).flow (Msh.labelsAt j) ((f true).flow.label z)
          Icc (u - m) (u + m) ⊆ (Msh.intervals j).run side → high P .vertical p z = 1 := by
  obtain ⟨Q,mq,area,valid⟩ := Msh.observed_area pair hy board size test
  refine ⟨Q,mq,area,?_⟩
  intro i j ij timed m small z hz out time u inside
  obtain ⟨k,hk,hit⟩ := fine_strip (fun t => (f false).flow.position z.1 (Msh.labelsAt t)) ij time
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  apply valid k (timed hk) z hz out hit
  apply Msh.backward_label pair hi.le (m := m) _ inside
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left lo)) small

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
