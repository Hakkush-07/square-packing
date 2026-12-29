module

public import SquarePacking.Deficiency.WallAllocation.Four
public import SquarePacking.Deficiency.WallAllocation.Cut
public import SquarePacking.Deficiency.WallAllocation.Rescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical inputs to the wall mesh

Use common_height for the two phase tests and axis_energy for
the omitted mass. The mesh below uses the same abscissas in cap
order and in space. The four allocations are fixed by four_cost. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Sampling LocalEstimates Spans

/-- The cost of omissions is independent of the mesh. The exclusions
for the primitive and discarded energy precede all choices of levels.
B can include failed endpoint tests and failed cap comparisons. -/
theorem joint_sample :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} {δ E ε : ℝ} (P : Packing (Fin n) k k),
      P.waste ≤ E → 1 ≤ E → 1 / Real.sqrt E ≤ δ / 2 → δ ≤ slopeCutoffAngle → 0 < ε →
      ∀ (dir : TransportDirection) {z ρ p : ℝ}, z ∈ Icc (0 : ℝ) k → 0 ≤ ρ → 0 ≤ p →
      let μ := volume.restrict (Ioc (0 : ℝ) k)
      let g := magnitude P.pinwheelCompletion δ (across dir)
      ∀ {j : ℕ}, Coverage (μ.restrict (Iic (j : ℝ))) (phase P dir z) ε ρ p →
        Coverage (μ.restrict (Iic (j : ℝ))ᶜ) (phase P dir z) ε ρ p →
      ∀ (far : Bool) {R : ℝ} {F G : Finset ℤ} {U B : Set ℝ}, 0 < R →
      MeasurableSet U → MeasurableSet B →
      let J := if far then Icc z (k + 5) else Icc (-5) z
      (∀ i ∈ F, (cell R i ∩ J).Nonempty → i ∈ G) →
      ∃ Z : Set ℝ, MeasurableSet Z ∧
        μ Z ≤ volume B + volume U + ENNReal.ofReal (C * E * Real.sqrt E / ε) +
          (∫⁻ w in (Icc (0 : ℝ) k \ U) ×ˢ (Icc (-5 : ℝ) (k + 5) \ cells R F),
            ENNReal.ofReal (g w ^ 2)) / ENNReal.ofReal (2 * ε) ∧
        (∀ x ∉ Z, x ∈ Icc (0 : ℝ) k ∧ x ∉ U ∧ x ∉ B) ∧
        ∀ {a : ℝ → ℝ} {A : ℝ}, 0 < A → Measurable a → Integrable a μ → (∀ x, 0 ≤ a x) →
          ∀ m : ℕ, ∃ l r : ℕ → Option ℝ,
            Admissible (Iic (j : ℝ)) Z a A m l ∧ Admissible (Iic (j : ℝ))ᶜ Z a A m r ∧
            (columns m l ++ columns m r).Pairwise (· < ·) ∧
            A * (2 * (m / (m + 1 : ℝ)) - mean m (fun i => value (captured g R G) (l i)) -
              mean m (fun i => value (captured g R G) (r i))) ≤
              p * (∫ x, a x ∂μ) + A * (2 * (5 * ε + ρ) + p * μ.real Z) := by
  obtain ⟨C, pc, mesh⟩ := finite_mesh
  refine ⟨C, pc, ?_⟩
  intro n k δ E ε P waste one small cut pe dir z ρ p hz nr np μ g j left right
    far R F G U B pr mu mb J keep
  obtain ⟨T, mt, size, choose⟩ := mesh P waste one small cut pe dir hz nr np left right
  have pE := zero_lt_one.trans_le one
  have pos : 0 < δ := by linarith [one_div_pos.mpr (Real.sqrt_pos.mpr pE)]
  have bound : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cut; linarith [Real.pi_pos]
  have cg : Continuous g := ((field_regular (P.pinwheelCompletion_disjoint
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) pos bound).1.comp
      (across dir).physical.continuous).norm
  let a := if far then z else (-5 : ℝ)
  let b := if far then (k : ℝ) + 5 else z
  have ids : J = Icc a b := by cases far <;> rfl
  have order : a ≤ b := by unfold a b; split <;> linarith [hz.1, hz.2]
  have sub : Icc a b ⊆ Icc (-5 : ℝ) (k + 5) := by
    unfold a b
    split <;> apply Icc_subset_Icc <;> linarith [hz.1, hz.2]
  rw [ids] at keep
  obtain ⟨D, md, cost, paid⟩ := missing_width cg pr pe order sub keep mu
  let bad := B ∪ U ∪ D ∪ (Icc (0 : ℝ) k)ᶜ
  have ms : MeasurableSet bad := ((mb.union mu).union md).union measurableSet_Icc.compl
  have good (x) (hx : x ∉ bad) : x ∈ Icc (0 : ℝ) k ∧ x ∉ U ∧ x ∉ B ∧ x ∉ D := by
    simp only [bad, mem_union, mem_compl_iff, not_or, not_not] at hx
    exact ⟨hx.2, hx.1.1.2, hx.1.1.1, hx.1.2⟩
  refine ⟨bad ∪ T, ms.union mt, ?_, ?_, ?_⟩
  · have inc : (bad ∪ T) ∩ Ioc (0 : ℝ) k ⊆ B ∪ U ∪ T ∪ D := by
      rintro x ⟨((h | h) | h) | h, board⟩
      · exact .inl (.inl h)
      · exact .inr h
      · exact (h (Ioc_subset_Icc_self board)).elim
      · exact .inl (.inr h)
    unfold μ
    rw [Measure.restrict_apply (ms.union mt)]
    apply (measure_mono inc).trans
    apply (measure_union_le ..).trans
    have nz : 0 < 2 * ε := by positivity
    refine add_le_add ((measure_union_le ..).trans (add_le_add (measure_union_le ..) size)) ?_
    apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr nz).ne')
      (.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact cost
  · intro x out
    obtain ⟨board, okay, ok, _⟩ := good x (fun h => out (.inl h))
    exact ⟨board, okay, ok⟩
  · intro a' A pa ma ia na
    apply choose far pa ma ia na ms
    intro x out
    obtain ⟨board, ok, _, outside⟩ := good x out
    refine ⟨board, ?_⟩
    have h := paid x board (fun hx => hx.elim ok outside)
    cases far <;> exact h

end SquarePacking.Deficiency.WallAllocation
