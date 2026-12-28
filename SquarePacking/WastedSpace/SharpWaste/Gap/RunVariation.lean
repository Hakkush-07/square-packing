module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunSnapshot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint variation on the selected physical band -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}

theorem separated_map {a u : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a u)
    {g : ℝ → ℝ} (m : Monotone g) :
    SeparatedSteps I (g ∘ a) (g ∘ u) := by
  intro i hi k hk ne
  simpa only [Function.comp_apply,m.map_min,m.map_max] using (ord i hi k hk ne).imp
    (@m _ _) (@m _ _)

theorem ordered_labels {v : Point → ℝ} (G : TransverseFlow v s) (y : ℝ) :
    StrictMono (fun z => G.label (z,y)) := by
  intro a b ab
  apply (G.strictMono_position y).lt_iff_lt.mp
  rwa [show G.position y (G.label (a,y)) = a from G.position_label (a,y),
    show G.position y (G.label (b,y)) = b from G.position_label (b,y)]

private theorem remove_price {c W : ℝ} (pc : 0 < c)
    {m g e : ℝ≥0∞} (cap : m ≤ ENNReal.ofReal (W * c))
    (h : ENNReal.ofReal c * g ≤ m + ENNReal.ofReal c * 2 * e) :
    g ≤ ENNReal.ofReal W + 2 * e := by
  rw [mul_comm,ENNReal.ofReal_mul pc.le] at cap
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pc).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_add,← mul_assoc]
  exact h.trans (add_le_add cap le_rfl)

/-- No averaging over displacements is left in this estimate. Both
endpoints of each step must be observations on the same family of
windows. The steps may skip any number of missing leaves. -/
theorem RunBudget.partition (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (sep : 2 * (q * (1 / x ^ 6)) < p)
    {a u : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a u)
    (V W : ℕ → Snapshot L y τ)
    (read : ∀ i ∈ I, MatchesRun f R j p q y τ (a i) (V i) ∧
      MatchesRun f R j p q y τ (u i) (W i)) :
    let F := (f (!j)).flow
    let G := (f j).flow
    let c := fun z => G.label (z,y)
    let flux := ∫⁻ t, lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t
    (∑ i ∈ I, ∑ side, (gainMass F G (V i) (W i) (c (a i)) (c (u i)) side +
        dropMass F G (V i) (W i) (c (a i)) (c (u i)) side)) ≤
      ENNReal.ofReal (4 * (S * x ^ 24) + η * x ^ 24) +
        2 * (I.card * (4 * ENNReal.ofReal τ) + 26 * flux) := by
  intro F G c flux
  have pair := matched_transverse f hl hp cap j
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨ν,law,tot⟩ := budget.2.2.2.2.1
  obtain ⟨⟨_,_,ready⟩,ft,_⟩ := budget.2.2.2.1
  exact remove_price (sub_pos.mpr sep) (tot _) (joint_variation
    (long := long f) pair (speed_line hl hp hs pair.smooth) sep law (selected_finite ready ft law)
    (separated_map ord (ordered_labels G y).monotone) V W
    (fun i hi => ⟨(read i hi).1.2.2,(read i hi).2.2.2⟩))

end SquarePacking.WastedSpace.SharpWaste.Gap
