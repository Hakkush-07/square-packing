module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniformly good paths for the width comparison
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {w : Point → ℝ≥0∞} {cost : ℝ → ℝ}

def Ticks (P : Packing (Fin n) L L) (d : TransportDirection)
    {v : Point → ℝ} (F : TransverseFlow v s) (γ y z h a ε : ℝ) (positive : Bool) :=
  ∀ right : Bool, let D := spanWidth P d F γ y right
    ∃ k : ℤ, |(1 - cos γ) * (D (z + clockShift d right positive h) - D z) - (h * a + k)| ≤ ε

private theorem cost_scale {x A E : ℝ} (px : 1 ≤ x) (ne : 0 ≤ E)
    (big : 7 * E + 6 * A ≤ x) :
    let p := x ^ 12
    let H := 1 / x ^ 2 / 2
    let D := E * x ^ 18
    D / H + 2 * (2 * p) * D / (p / x ^ 2) + D + 3 * (A * x ^ 18) / H ≤ x ^ 21 := by
  have pos := zero_lt_one.trans_le px
  dsimp only
  have h := mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ x ^ 2)
  have le := mul_le_mul_of_nonneg_left (one_le_pow₀ px (n := 2)) ne
  field_simp
  linarith only [h,le]

/-- For a fixed sample remove one set of paths, independent of the shift
and the span. A second deletion takes care of the two translates. -/
theorem clock_paths {M K : ℝ} (pm : 0 < M) (pk : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L δ γ t s r : ℝ} {P : Packing (Fin n) L L}
      {d : TransportDirection},
    0 ≤ L → P.waste ≤ M * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
    0 < γ → 0 ≤ t → 2 * t ≤ γ → (t + γ ^ 2) * x ^ 12 ≤ K →
    SingleHigh P.pinwheelCompletion δ t γ →
    ∀ (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
      s ≤ -5 → L + 5 ≤ r → ∀ y ∈ Icc 0 L, ∀ h ∈ Icc 0 (x ^ 12),
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (3 * x ^ 21) ∧
    ∀ z ∈ Icc (2 * x ^ 21) (L - 2 * x ^ 21), z ∉ U →
    ∀ {a e : ℝ} {positive : Bool},
      |traceLine P.pinwheelCompletion δ (across d) y z - directed positive a| ≤ e →
      (∀ u ∈ ({h, -h} : Set ℝ), crossError P.pinwheelCompletion δ (across d) y z u ≤
        1 / x ^ 2) → Ticks P d F γ y z h a (2 / x ^ 2 + h * e) positive := by
  obtain ⟨J,pj,entry⟩ := label_budget
  obtain ⟨V,pv,travel⟩ := uniform_travel
  obtain ⟨A,C,pa,pc,fee⟩ := width_cost
  obtain ⟨_,_,flow⟩ := packing_flow
  let K' := (A * K + C) * M
  let E := J * M
  have pe : 0 < E := by unfold E; positivity
  have pK : 0 < K' := by unfold K'; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (7 * E + 6 * K'),
    eventually_ge_atTop (2 * V * M)] with x hx large v
  intro n L δ γ t s r P d hl waste lo cap pg nt sep size single F start stop y hy h shift
  have px := zero_lt_one.trans_le hx
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  let H := 1 / x ^ 2 / 2
  have ph : 0 < H := by unfold H; positivity
  have sh : H ≤ 1 / 2 := div_le_div_of_nonneg_right
    (div_le_self zero_le_one (one_le_pow₀ hx)) (by norm_num)
  have hy' : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨cost,budget,est⟩ := entry P hl hp cap d (r := r) F (by linarith) (by linarith)
  obtain ⟨w,mw,total,ctrl⟩ := fee P hl hp hs pg nt sep (by positivity : 0 ≤ x ^ 12) single d
  have a : (∫ z, cost z) ≤ E * x ^ 18 :=
    est.trans ((mul_le_mul_of_nonneg_left waste pj.le).trans_eq (mul_assoc ..).symm)
  have c : (∫⁻ z, w z) ≤ ENNReal.ofReal (K' * x ^ 18) := by
    apply total.trans
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc A,show K' * x ^ 18 = (A * K + C) * (M * x ^ 18) by unfold K'; ring]
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left size pa.le) le_rfl) waste
      (P.waste_nonneg hl hl) (by positivity)
  obtain ⟨X,mx,cx,get⟩ := toll_exclusion budget hv hy' (by positivity : 0 < x ^ 12)
    (by positivity : 0 < x ^ 12 / x ^ 2) ph sh ph (by positivity) a mw c
  obtain ⟨U,mu,cu,good⟩ := triple_loss mx (by positivity)
    (cx.trans (ENNReal.ofReal_le_ofReal (cost_scale hx pe.le large))) h
  refine ⟨U,mu,cu,?_⟩
  intro z hz out a' e positive near diff right
  have hq : spanInterval L y right ⊆ Icc s r := by
    apply uIcc_subset_Icc hy'
    cases right <;> simp only [remote,ite_true,Bool.false_eq_true,ite_false,mem_Icc] <;>
      constructor <;> linarith
  have m := clock_sign d right positive h
  have step : clockShift d right positive h ∈ ({h,-h} : Set ℝ) := by simpa using m
  have bounds (t u) : |F.position t u - u| ≤ x ^ 21 / 2 := by
    have l := v.trans (le_self_pow₀ hx (by decide : 3 ≠ 0))
    linarith only [travel P hl hp hs F t u,mul_le_mul_of_nonneg_left waste pv.le,
      mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ x ^ 18)]
  rw [show 2 / x ^ 2 = 4 * H by unfold H; ring]
  apply clock_pair hp cap hy budget hv (div_le_div_of_nonneg_right lo (by norm_num)) ph.le
    (by positivity) (div_le_self (by positivity) (one_le_pow₀ hx (n := 2))) mw ctrl right
    positive hq shift near ((diff _ step).trans_eq (by ring))
  intro u hu
  obtain ⟨c₀,c₁,c₂⟩ := good z out
  have l := shift.2.trans (pow_le_pow_right₀ hx (by decide : 12 ≤ 21))
  have safe : u ∉ X ∧ |u-z| ≤ x ^ 21 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact ⟨c₀,by rw [sub_self,abs_zero]; positivity⟩
    rcases m with eq|eq <;> rw [eq,add_sub_cancel_left] <;>
      simp only [abs_neg,abs_of_nonneg shift.1] <;> exact ⟨by assumption,l⟩
  refine ⟨(get _ safe.1).1,(get _ safe.1).2,?_⟩
  let b := F.label (u,y)
  have eq : F.position y b = u := F.position_label (u,y)
  have now := bounds y b
  rw [eq] at now
  change F.position (remote L right) b ∈ _
  obtain ⟨l',h'⟩ := abs_le.mp (bounds (remote L right) b)
  constructor <;> linarith [abs_le.mp now,abs_le.mp safe.2,hz.1,hz.2]

end SquarePacking.WastedSpace.SharpWaste.Gap
