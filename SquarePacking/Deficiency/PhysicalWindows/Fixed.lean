module

public import SquarePacking.Deficiency.PhysicalWindows.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The joint physical estimate before averaging -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L} {α : Type} [Fintype α]

def longCost (T : α → Tube P.pinwheelCompletion δ) (R : α → Work) (ν μ : ℝ) :=
  ∑ i, bands (T i) (R i) ν μ

def profiles (T : α → Tube P.pinwheelCompletion δ) (R : α → Work) (l r K ρ η : ℝ) :=
  ∀ i, (R i).first ∈ Icc (l + 2 - 1 / 4) (l + 2) ∧
    (R i).last ∈ Icc (r - 3) (r - 3 + 1 / 4) ∧
    Selected (T i) (R i) ρ η (rowError ((T i).tilt K) ρ)

def joint (T : α → Tube P.pinwheelCompletion δ) (R : α → Work)
    (U ξ V N C e k M Z price : ℝ) :=
  ∀ {β : Type} [Fintype β] (S : β → Tube P.pinwheelCompletion δ),
    Parallel (Sum.elim T S) → ∀ {H b cap ν μ : ℝ}, ν ≤ μ → 0 ≤ cap → cap * U ≤ k * b →
    (∀ i, Shape (S i) U H b ξ V N C e) → (∀ i, Smooth (S i) U V) →
      longCost T R ν μ + (∑ i, charge (S i) M cap) ≤
        ENNReal.ofReal (price * P.waste) + ∑ i, edgeCost (S i) Z

/-- The same long profiles work for every short offset, every cap up
to the chosen maximum, and every ordered pair of band thresholds. -/
theorem physical_fixed :
    ∃ K J A Z C B : ℝ, 0 < K ∧ 0 < J ∧ 0 < A ∧ 0 < Z ∧ 0 < C ∧ 0 < B ∧
    ∀ {ε ξ : ℝ}, 0 < ε → 0 < ξ →
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
    ∀ D > (0 : ℝ), ∃ h > (0 : ℝ),
    ∀ {x V M N k p : ℝ}, 0 < x → 0 < V → 0 < M → 0 < N → 0 < k → 0 < p →
    ∃ e > (0 : ℝ),
    ∀ {α : Type} [Fintype α] {n : ℕ} {L δ l r U : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → δ ≤ ρ * η → 1 / U ≤ e → l + 5 ≤ r →
      ∀ T : α → Tube P.pinwheelCompletion δ, Rails T l r U K J A ρ ξ D h →
      ∃ R : α → Work, profiles T R l r K ρ η ∧
        joint T R U x V N C e k M Z (2 + ε + fee p k N B M * densityFactor) := by
  obtain ⟨K, J, A, Z, pK, pJ, pa, pz, offsets⟩ := fixed_offsets
  obtain ⟨C, pc, input⟩ := frozen_input
  obtain ⟨B, pb, cost⟩ := penalty_cost
  refine ⟨K, J, A, Z, C, B, pK, pJ, pa, pz, pc, pb, ?_⟩
  intro ε ξ pe pξ
  obtain ⟨τ, ρ, η, κ, acc, pk, fix⟩ := offsets pe pξ
  refine ⟨τ, ρ, η, κ, acc, pk, ?_⟩
  intro D pd
  obtain ⟨h, ph, apply⟩ := fix D pd
  refine ⟨h, ph, ?_⟩
  intro x V M N k p px pv pm pn pk' pp
  obtain ⟨e, pos, short⟩ := input pK pJ acc.split acc.trim pk px pv pm pn pk' pp
  refine ⟨e, pos, ?_⟩
  intro α _ n L δ l r U P hl hp hs small inv time T rails
  have hd := P.pinwheelCompletion_disjoint hl hl
  have pi : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨R, long, fixed⟩ := apply P hl hp hs small T rails.input
    (fun _ => l + 2) (fun _ => r - 3)
    fun i => by rw [(rails.times i).1, (rails.times i).2]; exact ⟨le_rfl, by linarith, le_rfl⟩
  refine ⟨R, long, ?_⟩
  intro β _ S par H b cap ν μ ord nc bound g smooth
  let I := kept S b M N cap
  have run (i) (hi : i ∈ I) :=
    short _ hd hp hs (g i) (smooth i) inv bound (mem_kept.mp hi)
  have sub : Parallel (Sum.elim T fun i : ↥I => S i) := by
    rintro (i | i) (j | j) d q a c
    · exact congrArg Sum.inl (rails.parallel _ _ d q a c)
    · exact (Sum.inl_ne_inr (par (.inl i) (.inr j) d q a c)).elim
    · exact (Sum.inr_ne_inl (par (.inr i) (.inl j) d q a c)).elim
    exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (par (.inr i) (.inr j) d q a c)))
  have base := fixed _ sub (fun i => (S i).l + 2) (fun i => (S i).r - 3)
    (fun i => frozen (S i)) (fun i => (run i i.property).1) ord cap
    (fun i => penalty (S i) M) (fun _ => 1) (fun _ => le_rfl)
  simp only [ENNReal.ofReal_one, one_mul] at base
  apply (sum_active pc pn pm px pk' pp pb nc bound g
    (fun i => cost _ hd hp pi (g i) pc pn pm) (fun i hi => (run i hi).2) base).trans
  have dis : Parallel S := fun i j d q a c => Sum.inr.inj (par (.inr i) (.inr j) d q a c)
  have total := sum_costs hl dis fun i => (g i).anchor.1.trans (g i).anchor.2
  have nf := fee_nn pp pk' pn pb pm
  have nw := P.waste_nonneg hl hl
  have nd := density_nn
  rw [add_mul (2 + ε), mul_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    add_right_comm]
  exact add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left total nf))) le_rfl

end SquarePacking.Deficiency.PhysicalWindows
