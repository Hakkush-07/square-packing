module

public import SquarePacking.WastedSpace.SharpWaste.Charging.CommonCharge
public import SquarePacking.WastedSpace.SharpWaste.Charging.Totals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unweighted six-term estimate before taking limits

The constant C bounds the sum of the restart costs divided by E.
There is only one copy of the packing waste on the right.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def multiplier (m ε t : ℝ) := (1 + ε) / m * (2 + t)

theorem six_terms :
    ∃ A M J : ℝ, 0 < A ∧ 0 < M ∧ 0 < J ∧
    ∀ {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
      {L δ ρ η κ τ m ε T e K N C E : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {long : α → Bool},
      Parallel Q → (∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
      0 < δ → δ ≤ Real.pi / 8 → Accuracy τ ρ η κ →
      0 ≤ K → 0 < e → 0 < N → 0 ≤ C → 0 < E →
      Selection Q R long L m ε T K e →
      ∀ Y : β → Batch e N, (∑ j, (Y j).cost) ≤ C * E → AssignedEnds long Q R Y →
      ∃ ν : α → Measure ℝ,
        (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) ∧
        ∀ μ : ℝ, six Q R long T μ ν / ENNReal.ofReal E ≤
          ENNReal.ofReal (multiplier m ε (τ + excess A M J ρ η δ) * (P.waste / E)
            + 25 * C * (K / N)) := by
  obtain ⟨A,M,J,ha,hm,hj,common⟩ := common_charge
  refine ⟨A,M,J,ha,hm,hj,?_⟩
  intro α β _ _ n L δ ρ η κ τ m ε T e K N C E P hl Q R long dis ready
    hp hs acc hk he hn hc hE S Y cost ends
  have base := common P hl dis ready hp hs acc
  have charges := end_charges hl hp hs ready hk he hn S.short Y cost ends
  have each (i : α) : ∃ ν, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last ν := by
    obtain ⟨_,_,r⟩ := ready i
    have le := Finset.single_le_sum (f := fun i => (Q i).total (R i))
      (fun i _ => bot_le) (Finset.mem_univ i)
    exact r.time_measure (P.pinwheelCompletion_disjoint hl hl) hp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le.trans base))
  choose ν law using each
  refine ⟨ν,law,fun μ => ?_⟩
  have mul := mul_le_mul_of_nonneg_left base
    (show 0 ≤ ENNReal.ofReal ((1 + ε) / m) from bot_le)
  apply (ENNReal.div_le_div_right ((S.bound hl hp hs ready law μ).trans
    (add_le_add mul charges)) _).trans
  have nr : 0 ≤ (1 + ε) / m := div_nonneg (by linarith [S.error]) S.mass.le
  have nx : 0 ≤ excess A M J ρ η δ :=
    mul_nonneg (mul_nonneg (by norm_num) (localLoss_nn ha.le hm.le hj.le acc.split acc.trim hp))
      ENNReal.toReal_nonneg
  have nw := P.waste_nonneg hl hl
  have pt := acc.pos
  rw [← ENNReal.ofReal_mul nr,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos hE]
  apply ENNReal.ofReal_le_ofReal
  unfold multiplier
  exact le_of_eq (by field_simp; ring)

end SquarePacking.WastedSpace.SharpWaste.Charging
