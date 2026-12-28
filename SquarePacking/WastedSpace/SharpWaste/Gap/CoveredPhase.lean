module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseBoxes
import Mathlib.Tactic.Linarith

/-! # A physical phase bound for sections covered by several boxes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real

variable {v w : Point → ℝ} {s r : ℝ} {G : TransverseFlow w r}

/-- The physical section of one transition can meet many boxes.
Overlap is counted in the plane over the entire family. -/
def FlightCover (F : TransverseFlow v s) (G : TransverseFlow w r)
    (L γ K : ℝ) (I : Finset ℕ) (c d : ℕ → ℝ) (X : ℕ → Set ℝ) :=
  ∃ (J : Finset ℕ) (step : ℕ → ℕ) (a b l u m : ℕ → ℝ) (Y : ℕ → Set ℝ),
    MapsTo step (J : Set ℕ) (I : Set ℕ) ∧
    (∀ i ∈ I, ∀ x ∈ X i, ∃ j ∈ J, step j = i ∧ x ∈ Y j) ∧
    (∀ j ∈ J, l j + 2 ≤ u j) ∧ (∀ j ∈ J, 4 * |γ| * (u j - l j) ≤ m j) ∧
    (∀ j ∈ J, a j + 2 * m j + 3 ≤ b j) ∧
    let Q := fun j => returnBox (a j) (b j) (l j) (u j) (m j)
    (∀ j ∈ J, Q j ⊆ rect L L) ∧
    (∀ z, (∑ j ∈ J, (Q j).indicator (fun _ => (1 : ℝ)) z) ≤ K) ∧
    (∀ j ∈ J, MeasurableSet (Y j)) ∧
    (∀ j ∈ J, Y j ⊆ Icc (a j + m j) (b j - m j)) ∧
    (∀ j ∈ J, ∀ x ∈ Y j, G.position x (c (step j)) ∈ Icc (l j) (u j)) ∧
    (∀ j ∈ J, ∀ x ∈ Y j,
      G.position (carryX F G (c (step j)) (d (step j)) x) (d (step j)) ∈ Icc (l j) (u j))

theorem covered_phase :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L γ δ σ s r K : ℝ}
      {P : Packing (Fin n) L L} {w : Point → ℝ}
      {F : TransverseFlow (returnVelocity P δ) s} {G : TransverseFlow w r}
      {I : Finset ℕ} {c d : ℕ → ℝ} {X : ℕ → Set ℝ},
    0 ≤ L → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ → TransversePair F G →
    FlightCover F G L γ K I c d X →
    ∃ E : ℕ → ℝ → ℝ≥0∞,
      (∀ i ∈ I, Measurable (E i) ∧ PhysicalResidual F G σ γ (c i) (d i) (X i) (E i)) ∧
      (∑ i ∈ I, ∫⁻ x in X i, E i x) ≤ ENNReal.ofReal (C * K * P.waste) := by
  obtain ⟨C,pc,boxes⟩ := phase_boxes (ι := ℕ)
  refine ⟨C,pc,?_⟩
  intro n L γ δ σ s r K P w F G I c d X hl hs shape pair cover
  obtain ⟨J,step,a,b,l,u,m,Y,map,sub,time,room,wide,board,overlap,my,inner,start,stop⟩ := cover
  obtain ⟨E,est,price⟩ := boxes hl hs shape pair J a b l u m (c ∘ step) (d ∘ step) Y
    time room wide board overlap my inner start stop
  let S := fun i => J.filter (fun j => step j = i)
  let h := fun j => (Y j).indicator (E j)
  have mh (i) (j) (hj : j ∈ S i) : Measurable (h j) :=
    ((est j (Finset.mem_filter.mp hj).1).1).indicator (my _ (Finset.mem_filter.mp hj).1)
  refine ⟨fun i x => ∑ j ∈ S i, h j x,?_,?_⟩
  · intro i hi
    refine ⟨Finset.measurable_fun_sum _ (mh i),?_⟩
    intro x hx q model
    obtain ⟨j,hj,eq,mem⟩ := sub i hi x hx
    have js : j ∈ S i := Finset.mem_filter.mpr ⟨hj,eq⟩
    apply le_trans _ (Finset.single_le_sum (f := fun j => h j x) (fun _ _ => zero_le) js)
    rw [show h j x = E j x from indicator_of_mem mem _]
    subst i
    exact (est j hj).2 x mem q model
  apply le_trans _ price
  rw [← Finset.sum_fiberwise_of_maps_to map]
  apply Finset.sum_le_sum
  intro i _
  apply (setLIntegral_le_lintegral _ _).trans
  rw [lintegral_finsetSum (S i) (mh i)]
  exact le_of_eq (Finset.sum_congr rfl fun j hj =>
    lintegral_indicator (my j (Finset.mem_filter.mp hj).1) (E j))

end SquarePacking.WastedSpace.SharpWaste.Gap
