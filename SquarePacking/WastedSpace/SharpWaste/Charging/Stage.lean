module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SixTerms
public import SquarePacking.WastedSpace.SharpWaste.Charging.Trims
public import SquarePacking.WastedSpace.SharpWaste.Charging.Tolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One stage of the unweighted common budget

Choose the accuracy and floor first. The uniform bounds on the
scaled windows may depend on the contact trims. Adjust both ends
before matching the selected pieces with the restart schedules.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem stage :
    ∃ K J C A : ℝ, 0 < K ∧ 0 < J ∧ 0 < C ∧ 0 < A ∧
    ∀ u ξ : ℝ, 0 < u → 0 < ξ →
    ∃ ρ > (0 : ℝ), ∀ D > (0 : ℝ), ∃ h > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ {α : Type*} [Fintype α] {n : ℕ} {L δ : ℝ}
      (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ δ₀ →
      ∀ {Q : α → Tube P.pinwheelCompletion δ}, Parallel Q →
      (∀ i, ∃ q b, (Q i).Scaled q K J A ρ ξ D h b) →
      ∀ a b : α → ℝ, (∀ i, (Q i).l + 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ (Q i).r - 3) →
      ∃ R : α → Work,
        (∀ i, (R i).first ∈ Icc (a i - 1 / 4) (a i) ∧ (R i).last ∈ Icc (b i) (b i + 1 / 4)) ∧
        δ ≤ Real.pi / 8 ∧ (∃ η κ, ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) ∧
        (∀ i, (Q i).total (R i) ≠ ∞) ∧
        ∀ {β : Type*} [Fintype β] {long : α → Bool} {m ε T e k N c E : ℝ},
          0 ≤ k → 0 < e → 0 < N → 0 ≤ c → 0 < E →
          Selection Q R long L m ε T k e →
          ∀ Y : β → Batch e N, (∑ j, (Y j).cost) ≤ c * E → AssignedEnds long Q R Y →
          ∃ ν : α → Measure ℝ,
            (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) ∧
            ∀ μ : ℝ, six Q R long T μ ν / ENNReal.ofReal E ≤
              ENNReal.ofReal (multiplier m ε u * (P.waste / E) + 25 * c * (k / N)) := by
  obtain ⟨K,J,C,A,hk,hj,hc,ha,prepare⟩ := Tube.prepare
  obtain ⟨X,M,Z,hx,hm,hz,main⟩ := six_terms
  refine ⟨K,J,C,A,hk,hj,hc,ha,?_⟩
  intro u ξ hu pξ
  obtain ⟨τ,ρ,η,κ,acc,pk,err⟩ := choose_trims hx hm hz hu
  refine ⟨ρ,acc.split,fun D hd => ?_⟩
  obtain ⟨h,ph,small⟩ := Tube.tolerance (J := J) hk hc ha acc pk pξ hd
  refine ⟨h,ph,min slopeCutoffAngle (ρ * η),
    lt_min slopeCutoffAngle_pos (mul_pos acc.split acc.trim),?_⟩
  intro α _ n L δ P hl hp hs Q dis scaled a b t
  have cutoff := hs.trans (min_le_left ..)
  have pi : δ ≤ Real.pi / 8 := cutoff.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  have fit (i) : ∃ R : Work, (R.first ∈ Icc (a i - 1 / 4) (a i) ∧
      R.last ∈ Icc (b i) (b i + 1 / 4)) ∧ ∃ B H, (Q i).Ready R ρ η κ B H := by
    obtain ⟨q,B,S⟩ := scaled i
    obtain ⟨R,l,r,y⟩ := prepare (P.pinwheelCompletion_disjoint hl hl) hp cutoff acc (Q i) q
      (small hp S) _ _ (t i).1 (t i).2.1 (t i).2.2
    exact ⟨R,⟨l,r⟩,_,_,y⟩
  choose R window ready using fit
  obtain ⟨_,_,_,_,_,_,common⟩ := common_charge
  have base := common P hl dis ready hp pi acc
  refine ⟨R,window,pi,⟨η,κ,ready⟩,fun i => ?_,?_⟩
  · have le := Finset.single_le_sum (f := fun i => (Q i).total (R i))
      (fun i _ => bot_le) (Finset.mem_univ i)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le.trans base)
  intro β _ long m ε T e k N c E k0 pe pn c0 pE sel Y cost assign
  obtain ⟨ν,law,bound⟩ := main P hl dis ready hp pi acc k0 pe pn c0 pE sel Y cost assign
  refine ⟨ν,law,fun μ => (bound μ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold multiplier
  have term := err δ (hs.trans (min_le_right ..))
  have pos := sel.mass
  have ne := sel.error
  have nw := P.waste_nonneg hl hl
  gcongr

end SquarePacking.WastedSpace.SharpWaste.Charging
