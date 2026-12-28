module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceExcess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The measured mesh pays for all additional margins -/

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

/-- The sum of the fine step errors and exceptional charges, independent
of whether the displacement is measured at the start or at the end. -/
theorem timed_charge
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pb : 0 < b)
    (pk : 0 < stride) (pd : 0 < d) (sb : b ≤ 1)
    (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2) :
    (∑ i ∈ Msh.timed, ENNReal.ofReal ((Msh.mesh.step i).cost + (Msh.mesh.step i).error)) ≤
      ENNReal.ofReal (8 * b ^ 3 * (a / x ^ 12 * (2 * S * x ^ 24))) := by
  let charge := fun i => (Msh.mesh.step i).cost + (Msh.mesh.step i).error
  have nc (i) : 0 ≤ charge i := add_nonneg (Msh.mesh.step i).nonneg (Msh.mesh.step i).tolerance
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have cost := (Msh.mesh.estimates pb sb (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)).1
  have inc : Msh.timed ⊆ Msh.mesh.indices := fun i hi =>
    Msh.actual.1.symm ▸ (Finset.mem_filter.mp hi).1
  have paid : (∑ i ∈ Msh.timed, charge i) ≤ 8 * b ^ 3 * (a / x ^ 12 * (2 * S * x ^ 24)) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => nc i)).trans
    unfold charge
    rw [Finset.sum_add_distrib]
    unfold Mesh.exceptional at cost
    linarith only [cost,Msh.mesh.noise,
      show 0 ≤ b ^ 3 * (a / x ^ 12 * (S * x ^ 24)) by positivity]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => nc i)]
  exact ENNReal.ofReal_le_ofReal paid

/-- Sum the excess over the actual whole blocks. Each fine step
contributes its exceptional charge, noise and distortion at most once. -/
theorem total_excess (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pb : 0 < b)
    (pk : 0 < stride) (pd : 0 < d) (sb : b ≤ 1)
    (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2)
    (pp : 0 < p) (small : p ≤ π) (tilt : √(2 * a) / 2 ≤ p * x ^ 6)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24)) :
    (∑ i ∈ Msh.nodes.wholeStarts, Msh.excess i) ≤
      ENNReal.ofReal ((256 * S + 1) * b ^ 3 * x ^ 24) := by
  let K := ENNReal.ofReal (1 - cos p)
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let Z := fun i => ∫⁻ z, leafFlux F G (c i) (c (i + 1)) z
  let charge := fun i => (Msh.mesh.step i).cost + (Msh.mesh.step i).error
  rw [show 256 * S + 1 = 128 * (2 * S) + 1 by ring]
  apply withdrawal_scale pa px (by positivity : 0 < 2 * S) pb pp small tilt _ flux
  rw [Finset.mul_sum]
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top flux
  apply (Finset.sum_le_sum (fun _ hi =>
    Msh.excess_bound pair px pa pk pd pp small tilt fin hi)).trans
  apply (Msh.nodes.whole_sum (Finset.Subset.refl _)
    (fun i => ENNReal.ofReal (charge i) + K * Z i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (Msh.timed_charge px pa ps pb pk pd sb fine half)
    (mul_le_mul_right (pair.leaf_flux_sum (separated_chain Msh.ordered Msh.timed)) _)

/-- The largest excess over the terminal segments of the preceding
block, including isolated errors. Missing predecessors are handled separately. -/
def trim (i : ℕ) := (Msh.excess (i - g)).toReal

/-- The same trim pays for every choice of the length of the final
segment. The map to the preceding whole block is injective. -/
theorem end_allowance {I : Finset ℕ} {Z' : ℝ}
    (nz : 0 ≤ Z') (cost : (∑ i ∈ Msh.nodes.wholeStarts, Msh.excess i) ≤ ENNReal.ofReal Z')
    (prior : ∀ i ∈ I, ∃ u ∈ Msh.nodes.wholeStarts, u + g = i) :
    (∑ i ∈ I, Msh.trim i) ≤ Z' ∧
      ∀ i ∈ I, ∀ n ≤ g, Msh.incoming (i - n) i ≤
        ENNReal.ofReal (Msh.trim i) + ENNReal.ofReal (16 * (n / (d : ℝ)) * x ^ 12 / a) := by
  have fin (i) (hi : i ∈ Msh.nodes.wholeStarts) : Msh.excess i ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := Msh.excess) (fun _ _ => zero_le) hi).trans cost)
  constructor
  · have inj : InjOn (fun i => i - g) ↑I := by
      intro i hi j hj eq
      obtain ⟨u,_,rfl⟩ := prior i hi
      obtain ⟨v,_,rfl⟩ := prior j hj
      dsimp only at eq
      omega
    have sub : I.image (fun i => i - g) ⊆ Msh.nodes.wholeStarts := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨k,hk,rfl⟩ := prior j hj
      rwa [Nat.add_sub_cancel]
    have total := (Finset.sum_le_sum_of_subset (f := Msh.excess) sub).trans cost
    rw [Finset.sum_image inj] at total
    unfold trim
    rw [← ENNReal.toReal_sum (fun i hi => fin _ (sub (Finset.mem_image_of_mem _ hi)))]
    exact ENNReal.toReal_le_of_le_ofReal nz total
  intro i hi n hn
  obtain ⟨u,hu,rfl⟩ := prior i hi
  unfold trim
  rw [Nat.add_sub_cancel,ENNReal.ofReal_toReal (fin u hu)]
  exact Msh.tail_gain u hn

theorem trace_allowance {I : Finset ℕ} {m D' : ℝ}
    (px : 0 < x) (pa : 0 < a) (pb : 0 < b) (len : b = g / (d : ℝ))
    (ps : 0 < S) (tiny : (256 * S + 1) * b ^ 2 ≤ 1)
    (cost : (∑ i ∈ Msh.nodes.wholeStarts, Msh.excess i) ≤
      ENNReal.ofReal ((256 * S + 1) * b ^ 3 * x ^ 24))
    (margin : 16 * b * x ^ 12 / a + 32 * D' < m)
    (prior : ∀ i ∈ I, ∃ u ∈ Msh.nodes.wholeStarts, u + g = i) :
    (∑ i ∈ I, Msh.trim i) ≤ b * x ^ 24 ∧
      ∀ i ∈ I, ∃ u ∈ Msh.nodes.wholeStarts, u + g = i ∧
        Msh.incoming u i < ENNReal.ofReal (m + Msh.trim i - 32 * D') := by
  obtain ⟨sum,bound⟩ := Msh.end_allowance (by positivity) cost prior
  constructor
  · exact sum.trans (by
      linarith only [mul_le_mul_of_nonneg_right tiny (by positivity : 0 ≤ b * x ^ 24)])
  intro i hi
  obtain ⟨u,hu,rfl⟩ := prior i hi
  refine ⟨u,hu,rfl,?_⟩
  have h := bound _ hi g le_rfl
  rw [Nat.add_sub_cancel,← len,← ENNReal.ofReal_add (by unfold trim; positivity)
    (by positivity)] at h
  have nz : 0 ≤ Msh.trim (u + g) := ENNReal.toReal_nonneg
  apply h.trans_lt
  exact (ENNReal.ofReal_lt_ofReal_iff (by
    linarith only [margin,nz,show 0 ≤ 16 * b * x ^ 12 / a by positivity])).mpr
      (by linarith only [margin])

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
