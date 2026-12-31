module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parallel windows and simultaneous slab assignments

The work intervals can have different lengths, masses, floors,
phase errors and budgets. Only the thresholds are shared.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {α : Type*} {ι : Type} {tile : ι → UnitSquare}
    {δ ρ η κ τ loss : ℝ} {Q : α → Tube tile δ} {R : α → Work}

def Parallel {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
    (Q : α → Tube tile δ velField reading) := ∀ i j, (Q i).d = (Q j).d →
  ∀ p, p ∈ (Q i).region → p ∈ (Q j).region → i = j

namespace Parallel

section
variable {v : Point → ℝ} {reading : TransportDirection → Point → ℝ}
    {Q : α → Tube tile δ v reading}

open Classical in
def windows (dis : Parallel Q) (R : α → Work) : Windows α where
  region d i := if (Q i).d = d then (Q i).region else ∅
  centers _ i := (R i).centers
  unique := by
    intro d i j p m n
    split_ifs at m n with h k
    · exact dis _ _ (h.trans k.symm) _ m n
    all_goals contradiction

variable (dis : Parallel Q)

theorem region (i : α) : (dis.windows R).region (Q i).d i = (Q i).region := by
  simp [windows]

theorem bound [Finite α] : ∃ C, ∀ d i p, p ∈ (dis.windows R).region d i → ‖p‖ ≤ C := by
  let := Fintype.ofFinite α
  choose C h using fun i => (Q i).bounded
  refine ⟨∑ i, |C i|,?_⟩
  intro d i p m
  unfold windows at m
  dsimp only at m
  split at m
  · exact ((h i _ m).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  contradiction

end

variable (dis : Parallel Q) (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)

include ready in
theorem separated : Separated (dis.windows R) := by
  intro d i
  obtain ⟨_,_,T⟩ := ready i
  exact T.slabs.separated

end Parallel

def slabTotal {v : Point → ℝ} {reading : TransportDirection → Point → ℝ}
    (Q : Tube tile δ v reading) (R : Work) := ∑ t ∈ R.kept, Q.slabValue t

theorem slab_charges [Fintype α] {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {Q : α → Tube P.pinwheelCompletion δ} (dis : Parallel Q)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    {G : Family P.pinwheelCompletion η} (full : Complete (dis.windows R) G ρ) :
    (∑ i, slabTotal (Q i) (R i)) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * P.waste) := by
  classical
  let β := Σ i, ↥(R i).kept
  have ex (b : β) : ∃ (D : Piece ℤ η ρ κ), ∃ K, D.t = b.2.val ∧
      D.variation = (Q b.1).slabValue b.2.val ∧
        Assigned (dis.windows R) P.pinwheelCompletion (Q b.1).d b.1 D K := by
    obtain ⟨_,_,T⟩ := ready b.1
    exact T.piece (P.pinwheelCompletion_disjoint hl hl) hp hs C (dis.region _) rfl b.2.property
  choose D K time value fit using ex
  have once (i : β) (_ : i ∈ Finset.univ) (j : β) (_ : j ∈ Finset.univ)
      (_ : (Q i.1).d = (Q j.1).d) (e : i.1 = j.1) (t : (D i).t = (D j).t) : i = j := by
    rw [time,time] at t
    rcases i with ⟨i,x⟩
    rcases j with ⟨j,y⟩
    dsimp only at e t
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext t)
  obtain ⟨F,m,sl⟩ := assigned_family Finset.univ D K (fun i => (Q i.1).d) Sigma.fst
    (dis.separated ready) once (fun i _ => fit i)
  have bound := finite_charge P hl (dis.windows R) F G sl full.smooth _ D m C δ full.long
  have eq : (∑ b, (D b).variation) = ∑ i, slabTotal (Q i) (R i) := by
    simp_rw [value]
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort _ (Q i).slabValue
  rwa [eq] at bound

end SquarePacking.WastedSpace.SharpWaste.Charging
