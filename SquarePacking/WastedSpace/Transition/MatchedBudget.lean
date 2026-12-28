module

public import SquarePacking.WastedSpace.Transition.Allowances
public import SquarePacking.WastedSpace.Transition.FullWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sharp angular estimate from the reduced variation budget -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter FourAngles
open Charging Joint

/-- Both physical fractions are controlled by one reduced bill. A
coarse estimate for all windows suffices in the hypotheses. In the
conclusion the low-angle part only counts full windows. -/
theorem matched_budget {M σ : ℝ} (hm : 1 ≤ M) (ps : 0 < σ) :
    ∃ ε q a₀ : ℝ, 0 < ε ∧ ε ≤ σ ∧ 0 < q ∧ 0 < a₀ ∧
    ∀ᶠ j : ℕ in atTop,
    let b := (j : ℝ)
    ∀ K D : ℝ, 0 < K → 0 < D → ∀ τ > (0 : ℝ), ∃ α ∈ Ioc (0 : ℝ) τ,
    ∀ U Z : ℝ, 0 ≤ U → 0 < Z → ∀ᶠ x : ℝ in atTop,
    ∀ {k n : ℕ} {a δ : ℝ}, 0 ≤ a → a ≤ a₀ → x ^ 30 = (k : ℝ) + a →
    1 / x ^ 2 ≤ δ → δ ≤ 1 / x → δ ≤ slopeCutoffAngle →
    ∀ P : Packing (Fin n) (x ^ 30) (x ^ 30), P.waste ≤ M * x ^ 18 →
    ∀ {s r J A ρ h B : ℝ}, s ≤ -10 → x ^ 30 + 10 ≤ r →
    ∀ f : Matched P x s r δ 10 α (b ^ 3) b K J A ρ (b⁻¹ ^ 4) D h b⁻¹ Z,
    Anchors f B → Guaranteed f U →
    ∀ R : Index f → Work, (∀ i, Adjusted (windows f i) (R i)) →
      (∃ η κ, ∀ i, ∃ C H, (windows f i).Ready (R i) ρ η κ C H) →
      (∀ i, (windows f i).total (R i) ≠ ∞) →
    ∀ ν : Index f → Measure ℝ,
      (∀ i, TimeMeasure
        ((trimmed (windows f) (long f) (1 / x ^ 7)) i |>.value (R i))
        (R i).first (R i).last (ν i)) →
      six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (x ^ 2) (1 / x ^ 7) ν /
          ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ X : TransportDirection → Set ℝ,
        (∀ d, volume (X d) ≤ ENNReal.ofReal (q * x ^ 30)) →
      (∀ d, SectionBound (shortSet (windows f) (long f) d) (windows f) R
        ((Z * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * b * (1 / x ^ 6)))) →
      let cost := reducedSix (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (full f X)
        (x ^ 2) (1 / x ^ 7) ν
      ∃ B T U V : ℝ,
        Transition.Spans (fraction P .horizontal) B T ∧
        Transition.Spans (fraction P .vertical) U V ∧
        2 * sideCoefficient * ((fraction P .horizontal) ^ (3 / 5 : ℝ) +
          (fraction P .vertical) ^ (3 / 5 : ℝ)) ≤ B + T + U + V ∧
        B + T + U + V ≤ normalized (x ^ 18) cost + σ := by
  obtain ⟨ε,β,z,a₀,pe,small,pb,ub,pz,pa,ua,loss⟩ := allowances hm ps
  have pm := zero_lt_one.trans_le hm
  have pq := (section_fraction pm pe).1
  refine ⟨ε,β * SharpWaste.Spans.fraction M ε / 4,a₀,pe,small,by positivity,pa,?_⟩
  filter_upwards [matched_spans hm pe pb ub] with j choose
  intro b K D pk pd τ pt
  obtain ⟨α,allowed,run⟩ := choose K D pk pd τ pt
  refine ⟨α,allowed,?_⟩
  intro U Z nu nz
  filter_upwards [run U Z nu nz, eventually_gt_atTop (0 : ℝ)] with x applyTests px
  intro k n a δ ha hu side lo hi angle P waste s r J A ρ h B start stop f anchors covers R
    adj ready finite ν law budget X width bound cost
  obtain ⟨room,upper,fee⟩ := loss a ⟨ha,hu⟩
  have tests := applyTests ha (hu.trans ua) side room lo hi angle P waste start stop
    f anchors covers R adj ready finite ν law budget X width
  have cheap := reduced_le_six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (full f X)
    (x ^ 2) (1 / x ^ 7) ν
    (full_le_base f X R _)
  have paid := (ENNReal.div_le_div_right cheap _).trans budget
  have actual : normalized (x ^ 18) cost ≤ 2 * M + ε := by
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top paid
    rw [ENNReal.toReal_ofReal (by positivity)] at le
    exact le
  obtain ⟨B₁,T,B₂,V,one,two,bill⟩ := joint_spans
    (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (full f X)
    (x ^ 2) (1 / x ^ 7) ν P (by positivity) pb pz (div_pos pe pb).le room upper
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top paid) (fun d => tests d (bound d))
  refine ⟨B₁,T,B₂,V,one,two,?_,bill.trans (fee _ ⟨ENNReal.toReal_nonneg,actual⟩)⟩
  rw [mul_add]
  exact (add_le_add (directional_bound one.fraction.1 one.bulk one.cost one.compare)
    (directional_bound two.fraction.1 two.bulk two.cost two.compare)).trans_eq
    (by ring)

end SquarePacking.WastedSpace.Transition
