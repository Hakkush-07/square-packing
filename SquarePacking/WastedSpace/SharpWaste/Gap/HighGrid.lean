module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HighTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing physical high variation across the long grid
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η μ : ℝ} {j : Bool}

def highGrid (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (j : Bool)
    (μ : ℝ) (i : ↥(f j).grid) := highTube ((f j).large i) μ

def gridWork (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (i : ↥(f j).grid) := R ⟨j,.inl i⟩

theorem grid_indices (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (j : Bool) (μ : ℝ) :
    shortSet (highGrid f j μ) (fun _ => false) (axis j) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  exact fun i => mem_short.mpr ⟨((f j).retained.tube i).axis,rfl⟩

/-- Both types of field can be treated by the same flight theorem.
The shortSet flag here selects all indices of the transformed grid. -/
theorem high_reading (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (μ : ℝ) (z : Point) :
    comparisonField (highGrid f j μ) (gridWork f R j) (fun _ => false) (axis j) z.2 z.1 =
      longReading f R j μ z := by
  classical
  rw [comparisonField,field,grid_indices,longReading]
  apply Finset.sum_congr rfl
  intro i _
  let T := (f j).large i
  let U := gridWork f R j i
  change (strip T z.2).indicator (fun _ => trace (highTube T μ) U z.2) z.1 =
    if live f R j z i then cut μ (T.clipped U z.2) else 0
  by_cases h : z.1 ∈ strip T z.2
  · rw [indicator_of_mem h,trace]
    by_cases m : z.2 ∈ Icc U.first U.last
    · rw [indicator_of_mem m,ite_eq_left (show live f R j z i from ⟨m,h⟩)]; rfl
    rw [indicator_of_notMem m,ite_eq_right (fun a => m a.1)]
  rw [indicator_of_notMem h,ite_eq_right (fun a => h a.2)]

theorem grid_measure (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) (px : 0 < x)
    (budget : RunBudget f R p q S σ η) (j : Bool) (nm : 0 ≤ μ) :
    let T := highGrid f j μ
    let U := gridWork f R j
    ∃ ν : ↥(f j).grid → Measure ℝ,
      (∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (ν i)) ∧
      (∀ i, SFinite ((T i).withEnds (U i) (ν i))) ∧
      movingMeasure T U (fun _ => false) ν (axis j) univ ≤
        ENNReal.ofReal (1 + 1 / x ^ 5) * ∫⁻ z, highCharge f R j μ z := by
  let T := highGrid f j μ
  let U := gridWork f R j
  obtain ⟨start,stop,adj,⟨⟨e,c,ready⟩,fin,_⟩,_⟩ := budget
  have each (i : ↥(f j).grid) :
      ∃ ν : Measure ℝ, TimeMeasure ((T i).value (U i)) (U i).first (U i).last ν ∧
        SFinite ((T i).withEnds (U i) ν) ∧ (T i).physicalMass (U i) ν univ ≤
          ENNReal.ofReal (x ^ 2 + 1 / x ^ 3) * eVariationOn (cellSeries f R j μ i) univ := by
    obtain ⟨B,H,good⟩ := ready ⟨j,.inl i⟩
    change ((f j).large i).Ready (U i) ρ e c B H at good
    have chosen := adj ⟨j,.inl i⟩
    change Adjusted ((f j).large i) (U i) at chosen
    have info := (f j).retained.tube i
    have low := chosen.1.2
    have hi := chosen.2.1
    rw [info.start] at low
    rw [info.stop] at hi
    apply high_measure hl hp hs good (fin ⟨j,.inl i⟩) info.slope info.transform
      (by linarith) (by linarith) nm
    intro t ht
    have span : t ∈ Icc s r := by
      exact ⟨by linarith only [info.start,good.start,ht.1],
        by linarith only [info.stop,good.stop,ht.2]⟩
    have w := ((f j).retained.retained i).2.2.1 t span
    rw [cell_width] at w
    rw [Tube.width,info.left,info.right,info.pos]
    linarith only [(abs_le.mp w).2]
  choose ν law sf lim using each
  refine ⟨ν,law,sf,?_⟩
  let V := fun (i : ↥(f j).grid) (_ : ℝ) => eVariationOn (cellSeries f R j μ i) univ
  change movingMeasure (highGrid f j μ) U (fun _ => false) ν (axis j) univ ≤
    ENNReal.ofReal (1 + 1 / x ^ 5) * ∫⁻ z, cellValue (x ^ 2) V z
  rw [← short_mass,grid_indices,cell_integral (v := V) (fun _ => measurable_const),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (lim i).trans_eq
  unfold V
  rw [setLIntegral_const,labels,volume_Ioo,cell_width,mul_comm _ (ENNReal.ofReal (x ^ 2)),
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end SquarePacking.WastedSpace.SharpWaste.Gap
