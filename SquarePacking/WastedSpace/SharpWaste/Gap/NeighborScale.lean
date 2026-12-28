module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AngleFee
public import SquarePacking.WastedSpace.SharpWaste.Gap.PathFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling the loss on neighboring labels
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open ThreeAngles Spans.Joint

private theorem planar_scale {x h p b a e K J R M : ℝ}
    (hx : 1 ≤ x) (step : h ∈ Ioc 0 (x ^ 12)) (sep : 2 * b < p) (nb : 0 ≤ b)
    (speed : 4 * p ≤ 1 / x ^ 2) (ne : 0 ≤ e) (le : e ≤ M * x ^ 18)
    (pk : 0 < K) (pj : 0 < J) (pr : 0 < R) (pm : 0 < M)
    (eq : a = J * M + 2 * (6 * (K * M) + (1 + R * M))) :
    J * e + 2 * ((2 * (1 / x ^ 2 * h) + 2 * (2 * (h / x ^ 2))) * (K * e) +
        (x ^ 21 + (p - 2 * b) * (h * (R * e)))) ≤ a * x ^ 28 := by
  have px := zero_lt_one.trans_le hx
  have nh := step.1.le
  have nc := (sub_pos.mpr sep).le
  have dh : h / x ^ 2 ≤ x ^ 10 := by
    rw [div_le_iff₀ (by positivity)]
    exact step.2.trans_eq (by ring)
  have ch : (p - 2 * b) * h ≤ x ^ 10 := by
    apply le_trans _ dh
    rw [div_eq_inv_mul,← one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) nh
  have l : J * e ≤ J * M * x ^ 28 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (by decide : 18 ≤ 28)) pm.le)) pj.le
  have m : (2 * (1 / x ^ 2 * h) + 2 * (2 * (h / x ^ 2))) * (K * e) ≤
      6 * (K * M) * x ^ 28 := by
    rw [one_div,inv_mul_eq_div]
    apply (mul_le_mul (by linarith only [dh] :
      2 * (h / x ^ 2) + 2 * (2 * (h / x ^ 2)) ≤ 6 * x ^ 10)
      (mul_le_mul_of_nonneg_left le pk.le) (by positivity) (by positivity)).trans_eq
    ring
  have t : (p - 2 * b) * (h * (R * e)) ≤ R * M * x ^ 28 := by
    rw [← mul_assoc]
    apply (mul_le_mul ch (mul_le_mul_of_nonneg_left le pr.le)
      (by positivity) (by positivity)).trans_eq
    ring
  rw [eq]
  linarith only [l,m,t,pow_le_pow_right₀ hx (by decide : 21 ≤ 28)]

private theorem sample_scale {x h M A : ℝ} (px : 1 ≤ x) (ph : 0 < h) (pm : 0 < M) :
    M * x ^ 18 / (1 / x ^ 2) + 2 * (2 * h) * (M * x ^ 18) / (h / x ^ 2) +
        M * x ^ 18 + 3 * (A * x ^ 28) / x ^ 5 ≤ (6 * M + 3 * A) * x ^ 23 := by
  have hx := zero_lt_one.trans_le px
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ px (by decide : 0 ≤ 5)) pm.le
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ px (by decide : 2 ≤ 5)) pm.le
  field_simp
  rw [pow_zero,mul_one] at b
  linarith only [b,c]

/-- The planar charge is O(x^28). A threshold x^5 per leaf discards
O(x^23) sample labels. A full transition over the step costs order x^6. -/
theorem neighbor_paths {M : ℝ} (pm : 0 < M) :
    ∃ N > (0 : ℝ), ∀ {n : ℕ} {L δ x s r t p b h y : ℝ} {P : Packing (Fin n) L L}
    {j : Bool} {V : ℝ → ℝ → ℝ} {E : Point → ℝ≥0∞}
    (F : TransverseFlow ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (G : TransverseFlow ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    2 ≤ x → h ∈ Ioc 0 (x ^ 12) → 0 ≤ L → s ≤ -5 → L + 5 ≤ r → y ∈ Icc 0 L →
    P.waste ≤ M * x ^ 18 → 0 < δ → δ ≤ slopeCutoffAngle → 0 ≤ t → t ≤ b → 2 * b < p →
    SingleHigh P.pinwheelCompletion δ t p → 4 * p ≤ 1 / x ^ 2 →
    Measurable E → (∫⁻ z, E z) ≤ ENNReal.ofReal (x ^ 21) →
    (∀ z : Point, above V (magnitude P.pinwheelCompletion δ (axis (!j))) z.2 z.1 ≤ E z) →
    ∃ cost, EntryBudget P.pinwheelCompletion δ (axis j) F r cost ∧
      ∃ w : Point → ℝ≥0∞, Measurable w ∧
        NeighborCost G (reading V p b) P j p (2 * (h / x ^ 2)) h w ∧
      ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (N * x ^ 23) ∧
        ∀ z ∉ X, Safe F cost y h (1 / x ^ 2) (h / x ^ 2) z ∧
          toll F w y r z ≤ ENNReal.ofReal (x ^ 5) := by
  obtain ⟨K,J,R,pk,pj,pr,fee⟩ := neighbor_cost
  obtain ⟨D,pd,entry⟩ := label_budget
  obtain ⟨_,_,flow⟩ := packing_flow
  let A := J * M + 2 * (6 * (K * M) + (1 + R * M))
  have pa : 0 < A := by unfold A; positivity
  refine ⟨6 * (D * M) + 3 * A,by positivity,?_⟩
  intro n L δ x s r t p b h y P j V E F G hx step hl start stop hy low hp cap nt tb sep single
    speed me ce err
  have px : 0 < x := by linarith
  have ph := step.1
  have hx' : 1 ≤ x := by linarith
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have reg := fun d => (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  obtain ⟨cost,budget,est⟩ := entry P hl hp cap (axis j) (r := r) F (by linarith) (by linarith)
  obtain ⟨w,mw,total,ctrl⟩ := fee (j := j) G (reg _) hl hp hs nt tb sep single speed
    (by positivity : 0 ≤ 2 * (h / x ^ 2)) ph.le (by positivity : 0 ≤ x ^ 21) me ce err
  have mass : (∫ z, cost z) ≤ D * M * x ^ 18 :=
    est.trans ((mul_le_mul_of_nonneg_left low pd.le).trans_eq (mul_assoc ..).symm)
  have area : (∫⁻ z, w z) ≤ ENNReal.ofReal (A * x ^ 28) := total.trans
    (ENNReal.ofReal_le_ofReal (planar_scale hx' step sep (nt.trans tb) speed (P.waste_nonneg hl hl)
      low pk pj pr pm rfl))
  have time : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have sh : 1 / x ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨X,mx,cx,get⟩ := toll_exclusion budget (reg _) time ph
    (by positivity : 0 < h / x ^ 2) (by positivity) sh (by positivity : 0 < x ^ 5)
    (by positivity) mass mw area
  exact ⟨cost,budget,w,mw,ctrl,X,mx,cx.trans
    (ENNReal.ofReal_le_ofReal (sample_scale hx' ph (by positivity))),get⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
