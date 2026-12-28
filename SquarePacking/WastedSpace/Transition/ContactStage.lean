module

public import SquarePacking.WastedSpace.Transition.ReducedVariation
public import SquarePacking.WastedSpace.SharpWaste.Charging.Stage
import Mathlib.Tactic.Linarith

/-! # One choice of time intervals and contact width for all cuts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging FourAngles

variable {α : Type} [Fintype α] {n : ℕ} {L δ ρ η κ : ℝ}
    {P : Packing (Fin n) L L} {Q : α → Tube P.pinwheelCompletion δ}

def Charged (Q : α → Tube P.pinwheelCompletion δ) (R : α → Work) (u v : ℝ) :=
  ∀ {D μ : ℝ}, 0 ≤ μ → (∀ i, ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ D) →
  (∀ i, tailProfile (Q i)) → ∀ (a : ℝ) (A : Set Point), Quiet P A D μ →
  ∀ keep : α → Bool, (∀ i, keep i = true → Far (Q i) a D A) →
  ∃ F : Contacts P a A v, (∑ i, (trimmed Q keep μ i).total (R i)) ≤
    ENNReal.ofReal (F.amount δ + u * P.waste)

omit [Fintype α] in
theorem trim_laws (hl : 0 ≤ L) (hp : 0 < δ) {R : α → Work}
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (fin : ∀ i, (Q i).total (R i) ≠ ∞) (keep : α → Bool) (μ : ℝ) :
    ∃ ν : α → Measure ℝ, ∀ i, TimeMeasure ((trimmed Q keep μ i).value (R i))
      (R i).first (R i).last (ν i) := by
  apply Classical.skolem.mp
  intro i
  obtain ⟨_,_,h⟩ := ready i
  exact (trim_ready h (keep i) μ).time_measure (P.pinwheelCompletion_disjoint hl hl)
    hp (trim_finite keep fin μ i)

theorem contact_stage :
    ∃ K J C A : ℝ, 0 < K ∧ 0 < J ∧ 0 < C ∧ 0 < A ∧
    ∀ u ξ : ℝ, 0 < u → 0 < ξ →
    ∃ ρ v : ℝ, 0 < ρ ∧ 0 < v ∧ ∀ D > (0 : ℝ), ∃ h > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ {α : Type} [Fintype α] {n : ℕ} {L δ : ℝ}
      (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ δ₀ →
      ∀ {Q : α → Tube P.pinwheelCompletion δ}, Parallel Q →
      (∀ i, ∃ q b, (Q i).Scaled q K J A ρ ξ D h b) →
      ∀ a b : α → ℝ, (∀ i, (Q i).l + 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ (Q i).r - 3) →
      ∃ R : α → Work,
        (∀ i, (R i).first ∈ Icc (a i - 1 / 4) (a i) ∧ (R i).last ∈ Icc (b i) (b i + 1 / 4)) ∧
        δ ≤ Real.pi / 8 ∧ (∃ η κ, ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) ∧
        (∀ i, (Q i).total (R i) ≠ ∞) ∧
        Charged Q R u v := by
  obtain ⟨K,J,C,A,hk,hj,hc,ha,prepare⟩ := Tube.prepare
  obtain ⟨X,M,Z,hx,hm,hz,main⟩ := protected_charge
  refine ⟨K,J,C,A,hk,hj,hc,ha,?_⟩
  intro u ξ hu pξ
  obtain ⟨τ,ρ,η,κ,acc,pk,err⟩ := choose_trims hx hm hz hu
  have pv : 0 < ρ - 4 * η := by
    linarith [acc.trim, acc.fine, mul_le_mul_of_nonneg_right acc.small acc.split.le]
  refine ⟨ρ,ρ - 4 * η,acc.split,pv,fun D hd => ?_⟩
  obtain ⟨h,ph,small⟩ := Tube.tolerance (J := J) hk hc ha acc pk pξ hd
  refine ⟨h,ph,min (min slopeCutoffAngle (1 / 2)) (ρ * η),
    lt_min (lt_min slopeCutoffAngle_pos (by norm_num)) (mul_pos acc.split acc.trim),?_⟩
  intro α _ n L δ P hl hp hs Q dis scaled a b t
  have cutoff := hs.trans ((min_le_left ..).trans (min_le_left ..))
  have slow : 2 * δ ≤ 1 := by linarith [hs.trans ((min_le_left ..).trans (min_le_right ..))]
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
  have fin (i) : (Q i).total (R i) ≠ ∞ := by
    have le := Finset.single_le_sum (f := fun i => (Q i).total (R i))
      (fun i _ => bot_le) (Finset.mem_univ i)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le.trans base)
  refine ⟨R,window,pi,⟨η,κ,ready⟩,fin,?_⟩
  intro W μ nm width shape r U quiet keep far
  obtain ⟨ν,law⟩ := trim_laws hl hp ready fin keep μ
  have good (i) : ∃ B H, (trimmed Q keep μ i).Ready (R i) ρ η κ B H := by
    obtain ⟨_,_,y⟩ := ready i
    exact ⟨_,_,trim_ready y (keep i) μ⟩
  have pay := main P hl (trim_parallel keep dis μ) good hp pi slow acc (D := W) width ν law r U
  obtain ⟨F,le⟩ := pay fun i => by
    obtain ⟨_,_,y⟩ := ready i
    exact window_zero y hp pi slow nm quiet (width i) (shape i) (far i) (law i)
  exact ⟨F,le.trans (ENNReal.ofReal_le_ofReal (add_le_add_right
    (mul_le_mul_of_nonneg_right (err δ (hs.trans (min_le_right ..))) (P.waste_nonneg hl hl)) _))⟩

end SquarePacking.WastedSpace.Transition
