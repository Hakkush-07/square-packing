module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping both members of each pair on the retained grid

The original set supplies the masks. A single smaller set of heights
works for both signs on both spans and loses at most one additional
energy tolerance.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

structure PathSet (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (u cost : ℝ → ℝ) (S G : Set ℝ) (x y a p σ H B : ℝ) : Prop where
  measurable : MeasurableSet G
  subset : G ⊆ S
  energy : ENNReal.ofReal (2 * (1 - a) - 5 * σ) ≤ ∫⁻ z in G, ENNReal.ofReal (u z ^ 2)
  safe : ∀ z ∈ G, ∀ t ∈ ({z,z + p,z + -p} : Set ℝ),
    Safe f.flow cost y p H B t ∧ OnGrid f y t

theorem SampleLine.paths {J₀ : ℝ} (line : SampleLine u g w S x a b T η ε σ L J₀)
    (ps : 0 ≤ σ)
    (budget : EntryBudget P.pinwheelCompletion δ d f.flow r cost)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (hy : y ∈ Icc s r) (pp : 0 < p) (sp : p ≤ J₀) (pb : 0 < B) (pH : 0 < H)
    (nz : 0 ≤ Z) {E : ℝ} (mass : (∫ z, cost z) ≤ E)
    (loss : (T / x ^ 12) ^ 2 * (3 * lostWidth E H B p Z) ≤ σ) :
    ∃ G, PathSet f u cost S G x y a p σ H B := by
  obtain ⟨X,mx,cx,ok⟩ := path_exceptions budget hv hy pp pb pH nz mass
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans mass
  have nonneg : 0 ≤ lostWidth E H B p Z := by unfold lostWidth; positivity
  obtain ⟨V,mv,cv,free⟩ := triple_loss mx nonneg cx p
  refine ⟨S \ V,line.measurable.diff mv,sdiff_subset,line.thin ps mv cv loss,?_⟩
  intro z hz t ht
  have mid := line.inside hz.1
  have hi := mid.2
  obtain ⟨left,up,down⟩ := free z hz.2
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl
  · exact ok _ ⟨by linarith [mid.1],by linarith⟩ left
  · exact ok _ ⟨by linarith [mid.1],by linarith⟩ up
  exact ok _ ⟨by linarith [mid.1],by linarith⟩ down

theorem PathSet.members (data : PathSet f u cost S G x y a p σ H B)
    {z : ℝ} (hz : z ∈ G) {t : ℝ} (ht : |t - z| = p ∨ t = z) :
    Safe f.flow cost y p H B t ∧ OnGrid f y t := by
  apply data.safe _ hz
  simp only [mem_insert_iff,mem_singleton_iff]
  rcases ht with eq | eq
  · rcases le_total 0 (t - z) with m | m
    · rw [abs_of_nonneg m] at eq
      exact .inr (.inl (by linarith))
    rw [abs_of_nonpos m] at eq
    exact .inr (.inr (by linarith))
  exact .inl eq

end SquarePacking.WastedSpace.SharpWaste.Spans
