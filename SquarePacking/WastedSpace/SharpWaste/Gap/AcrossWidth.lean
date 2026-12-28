module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width lost across a gap and the following block -/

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

/-- Start a test just before a gap and end it up to one block later.
The steps of different tests do not overlap. -/
theorem gap_steps {I : Finset ℕ} {j : ℕ} (sub : I ⊆ Msh.gaps) (len : j ≤ 1 + g)
    (cost : ℕ → ℝ≥0∞) :
    (∑ i ∈ I, ∑ k ∈ Finset.range j, cost (i + k)) ≤
      ∑ i ∈ Finset.range Msh.nodes.m, cost i := by
  have later {i k} (hi : i ∈ I) (hk : k ∈ I) (lt : i < k) : i + j ≤ k := by
    have block := Msh.nodes.whole_block (Msh.nodes.after_gap (sub hi))
    by_contra! h
    have step := (block.2 (k - (i + 1)) (by omega)).1
    rw [Nat.add_sub_of_le lt] at step
    exact (Finset.mem_sdiff.mp (sub hk)).2 step
  let add := fun p : ℕ × ℕ => p.1 + p.2
  have inj : InjOn add (↑(I ×ˢ Finset.range j) : Set (ℕ × ℕ)) := by
    rintro ⟨i,k⟩ h ⟨l,r⟩ h' same
    obtain ⟨hi,hk⟩ := Finset.mem_product.mp h
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp h'
    have a := Finset.mem_range.mp hk
    have b := Finset.mem_range.mp hr
    change i + k = l + r at same
    have e : i = l := by
      rcases lt_trichotomy i l with lt|eq|lt
      · have := later hi hl lt
        omega
      · exact eq
      have := later hl hi lt
      omega
    exact Prod.ext e (show k = r by omega)
  have inc : (I ×ˢ Finset.range j).image add ⊆ Finset.range Msh.nodes.m := by
    intro t ht
    obtain ⟨⟨i,k⟩,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,hk⟩ := Finset.mem_product.mp h
    have bound := (Msh.nodes.whole_block (Msh.nodes.after_gap (sub hi))).1
    have lt := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (show i + k < Msh.nodes.m by omega)
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := cost) inc)
  rw [Finset.sum_image inj,Finset.sum_product]

/-- In the initial coordinates, the width absent at the final
observation costs each intervening deletion and flux at most once. -/
theorem exit_chain (pair : TransversePair (f true).flow (f false).flow) (i j : ℕ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let charge := fun u => (∫⁻ z in deletions Msh.onSide u, leafJac F G (c u) z) +
      ∫⁻ z, leafFlux F G (c u) (c (u + 1)) z
    volume ((Msh.intervals i).run side \ Msh.blockRun i j) ≤
      ∑ k ∈ Finset.range j, charge (i + k) := by
  intro F G c charge
  let X := (Msh.intervals i).run side \ Msh.blockRun i j
  have mx : MeasurableSet X := ((Msh.intervals i).interval side).measurableSet.diff
    ((Msh.intervals (i + j)).pull_interval pair _ _ _).measurableSet
  have eq : leafX F G (c i) ⁻¹' X = Msh.onSide i \ Msh.onSide (i + j) := by
    have h : TransversePair (f (!false)).flow (f false).flow := pair
    change leafX (f (!false)).flow (f false).flow (Msh.labelsAt i) ⁻¹' X = _
    ext z
    simp only [X,mem_preimage,Set.mem_sdiff,blockRun,Snapshot.pull,carryX,
      Function.comp_apply,h.leaf_label,onSide,Snapshot.labels]
  apply (pair.mass_bounds (c i) mx pair.symm.slow).1.trans
  rw [leafMass,eq]
  clear mx eq X
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    have sub : Msh.onSide i \ Msh.onSide (i + (j + 1)) ⊆
        deletions Msh.onSide i ∪ (Msh.onSide (i + 1) \ Msh.onSide (i + 1 + j)) := by
      rw [show i + (j + 1) = i + 1 + j by omega]
      rintro z ⟨start,stop⟩
      by_cases mem : z ∈ Msh.onSide (i + 1)
      · exact Or.inr ⟨mem,stop⟩
      exact Or.inl ⟨start,mem⟩
    apply ((lintegral_mono_set sub).trans (lintegral_union_le ..)).trans
    have cost := (pair.transport_cost (c i) (c (i + 1))
      (Msh.onSide (i + 1) \ Msh.onSide (i + 1 + j))).trans (add_le_add (ih (i + 1)) le_rfl)
    apply (add_le_add le_rfl cost).trans_eq
    rw [Finset.sum_range_succ',Nat.add_zero]
    have step : (∑ k ∈ Finset.range j, charge (i + (k + 1))) =
        ∑ k ∈ Finset.range j, charge (i + 1 + k) :=
      Finset.sum_congr rfl fun k _ => congrArg charge (by omega)
    rw [step]
    rw [add_comm _ (_ + _),add_assoc]
    exact congrArg (_ + ·) (add_comm ..)

theorem gap_span_width (pair : TransversePair (f true).flow (f false).flow)
    {I : Finset ℕ} {j : ℕ} (sub : I ⊆ Msh.gaps) (len : j ≤ 1 + g) :
    let T := a / x ^ 12 * (S * x ^ 24)
    let K := ENNReal.ofReal (1 - cos p)
    K * (∑ i ∈ I, volume ((Msh.intervals i).run side \ Msh.blockRun i j)) ≤
      ENNReal.ofReal (T + b ^ 3 * T) + K * ∫⁻ t, lineFlux (returnVelocity P δ) t := by
  intro T K
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let D := fun i => ∫⁻ z in deletions Msh.onSide i, leafJac F G (c i) z
  let Z := fun i => ∫⁻ z, leafFlux F G (c i) (c (i + 1)) z
  have width := (Finset.sum_le_sum (s := I) fun i _ => Msh.exit_chain pair i j).trans
    (Msh.gap_steps sub len (fun i => D i + Z i))
  apply (mul_le_mul_right width K).trans
  rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_right (pair.leaf_flux_sum (separated_chain Msh.ordered _)) _)
  apply (Finset.sum_congr rfl (fun i _ => Msh.drop_eq pair i)).le.trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Msh.mesh.step i).deleted),← Msh.actual.1]
  exact ENNReal.ofReal_le_ofReal Msh.mesh.drops

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
