module

public import SquarePacking.WastedSpace.BelowInteger.Moments
public import SquarePacking.WastedSpace.BelowInteger.Sections
public import SquarePacking.WastedSpace.SharpWaste.Spans.LineLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small tilts and signed energy on the same family of lines
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

/-- The small-angle cutoff depends on the desired fraction of excluded
lines and the relative energy tolerance, independently of q. -/
theorem moment_sections {M ρ σ : ℝ} (hm : 1 ≤ M) (pr : 0 < ρ) (ps : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ x : ℝ in atTop, ∀ {q : ℝ}, 0 < q → 1 ≤ q * x ^ 9 →
    ∀ {n : ℕ} {δ : ℝ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)),
      P.waste ≤ M * q * x ^ 18 → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (ρ * (q * x ^ 30)) ∧ ∀ y ∉ X,
        smallMoment (fun t => magnitude P.pinwheelCompletion δ d (y,t)) (η / x ^ 12) ≤
          ENNReal.ofReal (σ * q) := by
  obtain ⟨C,pc,moment⟩ := tilt_moments hm
  obtain ⟨_,_,_,_,_,_,im⟩ := smoothed_moment_bound
  let l := min 1 (ρ * σ / (2 * C))
  have pl : 0 < l := lt_min one_pos (by positivity)
  have ul : l ≤ 1 := min_le_left ..
  have fee : l * (2 * C) ≤ ρ * σ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨l ^ 2,by positivity,pow_le_one₀ pl.le ul,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually (eventually_ge_atTop (1 / l))]
    with x hx large
  intro q pq enough n δ P low hp hs d
  have px := zero_lt_one.trans_le hx
  have pm := zero_lt_one.trans_le hm
  have hl : 0 ≤ q * x ^ 30 := by positivity
  let g := fun p => ‖capField P.pinwheelCompletion δ p‖
  have cg : Continuous g := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).1.norm
  have it : Integrable (fun p => min (g p) (l ^ 2 / x ^ 12) ^ 2) := by
    rw [show l ^ 2 / x ^ 12 = (l / x ^ 6) ^ 2 by rw [div_pow,← pow_mul]]
    exact ((im P hl low (by positivity) hp hs).2.2 (by positivity)).1
  have bound := (moment hx pq enough P low hp hs).2 pl ul
  have price : C * (l * q ^ 2 * x ^ 30 + q ^ 2 * x ^ 24) ≤ ρ * (q * x ^ 30) * (σ * q) := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pl).mp large)
      (by positivity : 0 ≤ C * q ^ 2 * x ^ 24),
      mul_le_mul_of_nonneg_right fee (by positivity : 0 ≤ q ^ 2 * x ^ 30)]
  obtain ⟨X,_,size,good⟩ := line_cuts ((cg.min continuous_const).pow 2)
    (fun _ => sq_nonneg _) it (mul_pos ps pq) (bound.trans price) d
  exact ⟨X,size,fun y hy => (good y hy).2.2⟩

theorem energy_lines {M ρ σ : ℝ} (pm : 0 < M) (pr : 0 < ρ) (ps : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ {q a : ℝ} {k : ℕ}, 0 < q → q ≤ 1 → 1 ≤ q * x ^ 9 →
      q = 2 * (1 - a) → q * x ^ 30 = k + a →
    ∀ {n : ℕ} {δ : ℝ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)),
      P.waste ≤ M * q * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (ρ * (q * x ^ 30)) ∧
      ∀ y ∈ Icc 0 (q * x ^ 30), y ∉ X →
        ENNReal.ofReal (2 * (1 - a) - σ * q) ≤
          lineEnergy d (signedField P.pinwheelCompletion δ) y := by
  obtain ⟨C,pc,get⟩ := energy_sections pm ps
  filter_upwards [get,eventually_gt_atTop (0 : ℝ),
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop (C / ρ))]
    with x go px large
  intro q a k pq sq enough eq side n δ P low lo cap d
  have bound := @go n k a δ (by linarith) (by linarith)
  rw [← side,← eq] at bound
  refine ⟨_,(bound enough P low lo cap d).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pr).mp large)
      (by positivity : 0 ≤ q * x ^ 27)]
  intro y hy out
  rw [← eq,← one_sub_mul]
  exact le_of_not_ge fun h => out ⟨hy,h⟩

end SquarePacking.WastedSpace.BelowInteger
