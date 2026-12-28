module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform path selection on both spans

The bound on individual peaks is fixed before the width constant
and the board. All three paths remain in the margin in which
the masks are constant and both exterior phases agree.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

structure PathData (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (u cost : ℝ → ℝ) (S G : Set ℝ) (x y a p σ H : ℝ) : Prop
    extends PathSet f u cost S G x y a p σ H (p / x) where
  budget : EntryBudget P.pinwheelCompletion δ d f.flow r cost
  smooth : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ))
  low : H ≤ δ / 2
  small : H ≤ 1 / 2
  travel : ∀ z t, |f.flow.position t z - z| ≤ L / x ^ 9 / 4

theorem retain_scaled {C T σ : ℝ} (pc : 0 < C) (pt : 0 < T) (ps : 0 < σ) :
    ∃ b₀ > (0 : ℝ), ∀ Z ≥ (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ (q : ℝ), 0 < q → 1 ≤ q * x ^ 9 →
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)},
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ C * q * x ^ 18 →
    ∀ {d : TransportDirection} {s r W M e α β U N k K J A ρ ξ D h γ : ℝ}
      (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ (Z * q * x ^ 23)),
      s ≤ -1 → 0 ≤ r → ∀ {y p a b η ε : ℝ} {u g w : ℝ → ℝ} {S : Set ℝ},
      y ∈ Icc s r → 0 < p → p ≤ x ^ 12 →
        SampleLine u g w S x a b T η ε (σ * q) (q * x ^ 30) (q * x ^ 21) →
        ∃ cost G, PathData f u cost S G x y a p (σ * q) (b₀ / x ^ 6) := by
  obtain ⟨A,pa,budget⟩ := label_budget
  obtain ⟨V,pv,travel⟩ := uniform_travel
  obtain ⟨_,_,flow⟩ := packing_flow
  have ac := mul_pos pa pc
  have pk := peak_cut_pos ac pt ps
  refine ⟨_,pk,?_⟩
  intro Z nz
  filter_upwards [path_scale (Z := Z) ac pt ps,eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop (4 * V * C))]
    with x scale one far
  intro q pq big n δ P lo cap waste d s r W M e α β U N k K J A' ρ ξ D h γ f start stop
    y p a b η ε u g w S hy pp sp line
  have px := zero_lt_one.trans_le one
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have hl : 0 ≤ q * x ^ 30 := by positivity
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  obtain ⟨cost,good,area⟩ := budget P hl hp cap d f.flow start stop
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  obtain ⟨small,pb,_,loss⟩ := scale p pp
  have low := small.trans (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))
  have mass : (∫ z, cost z) ≤ A * C * q * x ^ 18 :=
    area.trans ((mul_le_mul_of_nonneg_left waste pa.le).trans_eq (by ring))
  have room : p ≤ q * x ^ 21 := by
    linarith only [sp,mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ x ^ 12)]
  have loss' : (T / x ^ 12) ^ 2 * (3 * lostWidth (A * C * q * x ^ 18)
      (peakCut (A * C) T σ / x ^ 6) (p / x) p (Z * q * x ^ 23)) ≤ σ * q := by
    apply le_trans _ (mul_le_mul_of_nonneg_right loss pq.le)
    exact le_of_eq (by unfold lostWidth; ring)
  obtain ⟨G,path⟩ := line.paths (mul_pos ps pq).le good hv hy pp room pb
    (by positivity) (by positivity) mass loss'
  refine ⟨cost,G,path,good,hv,low,low.trans (by linarith [Real.pi_le_four]),?_⟩
  intro z t
  apply (travel P hl hp hs f.flow t z).trans
  apply (mul_le_mul_of_nonneg_left waste pv.le).trans
  rw [show q * x ^ 30 / x ^ 9 = q * x ^ 21 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right far (by positivity : 0 ≤ q * x ^ 18)]

theorem retain_paths {C T σ : ℝ} (pc : 0 < C) (pt : 0 < T) (ps : 0 < σ) :
    ∃ b₀ > (0 : ℝ), ∀ Z ≥ (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ C * x ^ 18 →
    ∀ {d : TransportDirection} {s r W M e α β U N k K J A ρ ξ D h γ : ℝ}
      (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ (Z * x ^ 23)),
      s ≤ -1 → 0 ≤ r → ∀ {y p a b η ε : ℝ} {u g w : ℝ → ℝ} {S : Set ℝ},
      y ∈ Icc s r → 0 < p → p ≤ x ^ 12 → SampleLine u g w S x a b T η ε σ →
        ∃ cost G, PathData f u cost S G x y a p σ (b₀ / x ^ 6) := by
  obtain ⟨b,pb,get⟩ := retain_scaled pc pt ps
  refine ⟨b,pb,?_⟩
  intro Z nz
  filter_upwards [get _ nz,eventually_ge_atTop (1 : ℝ)] with x paths hx
  have h := @paths 1 one_pos (by rw [one_mul]; exact one_le_pow₀ hx)
  rw [one_mul,mul_one C,mul_one Z,mul_one σ,one_mul] at h
  exact @h

end SquarePacking.WastedSpace.SharpWaste.Spans
