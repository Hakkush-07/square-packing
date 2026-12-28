module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FixedMaterial
public import SquarePacking.WastedSpace.SharpWaste.Gap.PathFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a single area exception to errors on individual leaves
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {μ d q ε : ℝ}

theorem section_loss {v : Point → ℝ} {F : TransverseFlow v s} {cost : ℝ → ℝ}
    {Q : Set Point} {E B τ y : ℝ} {i : TransportDirection}
    (budget : EntryBudget P.pinwheelCompletion δ i F r cost)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r) (mass : (∫ z, cost z) ≤ E)
    (mq : MeasurableSet Q) (nb : 0 ≤ B) (area : volume Q ≤ ENNReal.ofReal B) (pt : 0 < τ) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (7 * E + 3 * B / τ) ∧
      ∀ z ∉ U, ∃ W : Set ℝ, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal τ ∧
        ∀ t ∈ Icc s r, t ∉ W → (move F y t z,t) ∉ Q := by
  let w := Q.indicator fun _ => (1 : ℝ≥0∞)
  have mw : Measurable w := measurable_const.indicator mq
  have fee : (∫⁻ z, w z) ≤ ENNReal.ofReal B := by
    unfold w
    rw [lintegral_indicator mq,setLIntegral_const,one_mul]
    exact area
  obtain ⟨U,mu,cu,ok⟩ := toll_exclusion budget hv hy zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl pt nb mass mw fee
  refine ⟨U,mu,cu.trans (ENNReal.ofReal_le_ofReal (by linarith)),?_⟩
  intro z out
  let W := (fun t => (move F y t z,t)) ⁻¹' Q
  have m : MeasurableSet W :=
    ((F.continuous_trajectory (F.label (z,y))).prodMk continuous_id').measurable mq
  refine ⟨W ∩ Icc s r,m.inter measurableSet_Icc,?_,fun _ ht h a => h ⟨a,ht⟩⟩
  have h := (ok z out).2
  change (∫⁻ t in Icc s r, W.indicator (fun _ => (1 : ℝ≥0∞)) t) ≤ _ at h
  rwa [lintegral_indicator m,setLIntegral_const,one_mul,Measure.restrict_apply m] at h

/-- For a retained label, the same exceptional times are used for
the two readings, the fixed crossing set, and any extra planar test. -/
def Follows (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p b μ y u : ℝ) (T W : Set ℝ) (Q : Set Point) :=
  ∀ t ∈ Icc 0 L, t ∉ W → let z := (move (f j).flow y t u,t)
    z ∈ rect L L → OnMaterial f R j p b μ T z ∧ z ∉ Q

theorem leaf_errors :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {μ d q ε τ : ℝ},
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → s ≤ -5 → L + 5 ≤ r → 0 ≤ ε → 0 < τ →
    Leaves f R μ d q ε → ∀ j,
    ∃ T : Set ℝ, FixedLabels (f j).flow (f (!j)).flow L (ε * x ^ 24 + C * P.waste) T ∧
    ∀ y ∈ Icc 0 L, ∀ Q : Set Point, MeasurableSet Q →
      volume Q ≤ ENNReal.ofReal (ε * x ^ 36) →
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal
      (ε * x ^ 24 + C * P.waste + 3 * (3 * ε * x ^ 36 + P.waste) / τ) ∧
    ∀ u ∈ Icc 0 L, u ∉ U → ∃ W : Set ℝ, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal τ ∧
      Follows f R j (d * (1 / x ^ 6)) (q * (1 / x ^ 6)) μ y u T W Q := by
  obtain ⟨V,pv,fix'⟩ := fixed_material
  obtain ⟨B,pb,entry⟩ := label_budget
  obtain ⟨_,_,flow⟩ := packing_flow
  refine ⟨V + 7 * B,by positivity,?_⟩
  intro n L x s r δ M α N k K J A ρ ξ D h γ Z P f R μ d q ε τ hl hp cap start stop ne pt
    both j
  have nw := P.waste_nonneg hl hl
  obtain ⟨T,⟨mt,ct,upper⟩,X,mx,cx,get⟩ := fix' hl hp cap start stop ne both j
  have le := ENNReal.ofReal_le_ofReal (show ε * x ^ 24 + V * P.waste ≤
    ε * x ^ 24 + (V + 7 * B) * P.waste by nlinarith)
  refine ⟨T,⟨mt,ct.trans le,fun b => (upper b).trans le⟩,?_⟩
  intro y hy Q mq cq
  obtain ⟨U,mu,cu,ok⟩ := get y hy
  have area : volume (X ∪ Q) ≤ ENNReal.ofReal (3 * ε * x ^ 36 + P.waste) := by
    refine (measure_union_le ..).trans ((add_le_add cx cq).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs (axis j)).1
  obtain ⟨cost,g,small⟩ := entry P hl hp cap (axis j) (r := r) (f j).flow
    (by linarith) (by linarith)
  have sub : Icc 0 L ⊆ Icc s r := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨V',mv,cv,good⟩ := section_loss g hv (sub hy) small (mx.union mq) (by positivity) area pt
  refine ⟨U ∪ V',mu.union mv,(measure_union_le ..).trans ((add_le_add cu cv).trans ?_),?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg pv.le nw])
  intro u hu keep
  obtain ⟨W,mw,cw,away⟩ := good u fun h => keep (.inr h)
  refine ⟨W,mw,cw,?_⟩
  intro t ht out z hz
  have clear := away t (sub ht) out
  exact ⟨ok u hu (fun h => keep (.inl h)) z hz rfl (fun h => clear (.inl h)),
    fun h => clear (.inr h)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
