module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ShortComparison
public import SquarePacking.WastedSpace.SharpWaste.Spans.TwoApproximations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Put the comparison and the two profile errors on a common scale

The side is chosen after the constants in the tilt estimate, the
slope price and the transverse weight.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

theorem profile_scale {k α T : ℝ} (nk : 0 ≤ k) (pa : 0 < α) (pt : 0 < T)
    (D Y N : ℝ) (pn : 0 < N) :
    ∀ᶠ x : ℝ in atTop, ∀ δ : ℝ, 1 / x ^ 2 ≤ δ →
    6 ≤ x ^ 2 ∧ (D + Y) * (1 / x ^ 3) < δ ∧
      3 * x ^ 2 * (k * (1 / x ^ 6)) ≤ 1 / 2 ∧
      tiltLimit T N k α (x ^ 2) (1 / x ^ 6) ≤ δ / 2 ∧
      2 * Real.pi * (3 * x ^ 2) *
        (tiltLimit T N k α (x ^ 2) (1 / x ^ 6) + k * (1 / x ^ 6)) ≤ 1 := by
  let H := 6 * (k + α) + T * N
  have grow := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [eventually_gt_atTop (D + Y),grow.eventually (eventually_ge_atTop 6),
    grow.eventually (eventually_ge_atTop (2 * H)),
    grow.eventually (eventually_ge_atTop (6 * Real.pi * (H + k))),
    eventually_ge_atTop (1 : ℝ)] with x large wide cap scale one
  intro δ lo
  have p := zero_lt_one.trans_le one
  have law : tiltLimit T N k α (x ^ 2) (1 / x ^ 6) = H / x ^ 4 := by
    unfold tiltLimit H
    field_simp
    ring
  rw [law]
  have sq : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ one (by decide)
  refine ⟨wide,lt_of_lt_of_le ?_ lo,?_,?_,?_⟩
  · field_simp
    exact large
  · field_simp
    unfold H at cap
    linarith [mul_pos pt pn]
  · apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    linarith
  have small : k * (1 / x ^ 6) ≤ k / x ^ 4 := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left nk (by positivity) (pow_le_pow_right₀ one (by decide))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl small)
    (by positivity : 0 ≤ 2 * Real.pi * (3 * x ^ 2)))
  field_simp
  linarith only [scale]

variable {L x s r δ M α N k K J A ρ ξ D h γ Z B : ℝ} {n : ℕ}
    {P : Packing (Fin n) L L}

def Approximations (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (C G V H : ℝ) :=
  ∀ j, let g := magnitude P.pinwheelCompletion δ (axis j)
       let r' := fun i => R ⟨j,.inl i⟩
       let cost := (2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * P.waste)
       movingError (x ^ 2) (f j).large r' g (f j).flow.position ≤ ENNReal.ofReal cost ∧
       straightError (x ^ 2) (f j).large r' g ≤
         ENNReal.ofReal cost + ENNReal.ofReal (V * P.waste ^ 2) ∧
       ComparisonBounds (f j) (fun i => R ⟨j,.inr i⟩) H G

theorem matched_approximations :
    ∃ C G V H : ℝ, 0 < C ∧ 0 < G ∧ 0 < V ∧ 0 < H ∧
    ∀ {K α N k D γ ξ : ℝ}, 0 < K → 0 < α → 0 < N → 0 ≤ k → 0 < D →
      γ ≤ 1 / 10 → 0 ≤ ξ →
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L},
      0 ≤ L → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
    ∀ {s r M J A ρ h Z B : ℝ}
      {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}, Anchors f B →
    ∀ R : Index f → Work, (∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H) →
      Approximations f R C G V H := by
  obtain ⟨C,V,Y,pc,pv,_,long⟩ := two_approximations
  obtain ⟨H,G,T,ph,pg,pt,short⟩ := short_comparison
  refine ⟨C,G,V,H,pc,pg,pv,ph,?_⟩
  intro K α N k D γ ξ pk pa pn nk pd sg nf
  filter_upwards [profile_scale nk pa pt D Y N pn,eventually_gt_atTop (0 : ℝ)]
    with x data px
  intro n L δ P hl lo hs s r M J A ρ h Z B f anchors R ready
  obtain ⟨η,κ,ready⟩ := ready
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have ht : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨big,thin,slow,cap,scale⟩ := data δ lo
  intro j
  obtain ⟨X,_,_,anchored,fit⟩ := anchors j
  obtain ⟨moving,straight⟩ := long P hl hp ht (R := fun i => R ⟨j,.inl i⟩)
    (η := η) (κ := κ) (f j).retained (by positivity) sg pk pd thin (fun i => ready ⟨j,.inl i⟩)
  exact ⟨moving,straight,short P hl hp hs (η := η) (κ := κ) (f j) big (by positivity)
    pn nk pa nf sg slow cap scale anchored fit _ (fun i => ready ⟨j,.inr i⟩)⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
