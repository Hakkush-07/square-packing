module

public import SquarePacking.WastedSpace.BelowInteger.Lines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Straight sections at a moving distance from the integer

Write q = 2(1-r) and take the side length to be q x³⁰. The waste budget
is then proportional to q x¹⁸. Once q x⁹ ≥ 1, the proportion of exceptional
lines is O(x⁻³), with no dependence of the implied constant on r.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open SharpWaste Filter

private theorem width {E q x M c : ℝ} (pe : 0 ≤ E) (pq : 0 < q) (px : 0 < x)
    (pm : 0 < M) (pc : 0 < c) (enough : 1 ≤ q * x ^ 9) (low : E ≤ M * q * x ^ 18) :
    E + c * q * (E / (1 / x ^ 9)) + 1 / x ^ 9 * E ^ 2 ≤
      (M + c * M + M ^ 2) * q ^ 2 * x ^ 27 := by
  calc
    _ ≤ M * q * x ^ 18 + c * q * (M * q * x ^ 18 / (1 / x ^ 9)) +
        1 / x ^ 9 * (M * q * x ^ 18) ^ 2 := by gcongr
    _ = M * q * x ^ 18 + (c * M + M ^ 2) * q ^ 2 * x ^ 27 := by field_simp; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left enough (show 0 ≤ M * q * x ^ 18 by positivity)]

/-- Both directions, with a relative energy tolerance. The bound applies
to any board under the given waste budget and does not require an exact
relation between its side length and x. -/
theorem energy_sections {M σ : ℝ} (pm : 0 < M) (ps : 0 < σ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ {n k : ℕ} {r δ : ℝ},
      1 / 2 ≤ r → r < 1 →
      let q := 2 * (1 - r)
      1 ≤ q * x ^ 9 → ∀ P : Packing (Fin n) (k + r) (k + r),
      P.waste ≤ M * q * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 →
      ∀ d : TransportDirection,
      volume {y ∈ Icc 0 (k + r) | lineEnergy d (signedField P.pinwheelCompletion δ) y ≤
        ENNReal.ofReal ((1 - σ) * q)} ≤ ENNReal.ofReal (C * q * x ^ 27) := by
  obtain ⟨A,η,pa,pt,bound⟩ := signed_line_bound
  let c := min (1 / 4) (σ / 4)
  have pc : 0 < c := lt_min (by norm_num) (by positivity)
  have small : c ≤ 1 / 4 := min_le_left ..
  have loss : c ≤ σ / 4 := min_le_right ..
  refine ⟨A * (M + c * M + M ^ 2) / c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 9 ≠ 0)).eventually (eventually_ge_atTop (1 / η)),
    (tendsto_pow_atTop (by decide : 18 ≠ 0)).eventually
      (eventually_ge_atTop (1 / σ))] with x one size gap
  intro n k r δ hr hu q enough P low lo hi d
  have px := zero_lt_one.trans_le one
  have pq : 0 < q := by unfold q; linarith
  have ht : 1 / x ^ 9 ≤ η := (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ pt).mp size)
  have hδ : 1 / x ^ 9 ≤ δ ^ 2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) lo 2)
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by decide))
  have hε : c * q ≤ 1 - r := by
    have eq : q = 2 * (1 - r) := rfl
    linarith only [eq,mul_le_mul_of_nonneg_right small pq.le,pq]
  have b := bound (by positivity) ht (lt_of_lt_of_le (by positivity) lo) hi hδ
    (mul_pos pc pq) (hε.trans (by linarith)) hε P d
  have t : (1 / x ^ 9) ^ 2 ≤ σ := by
    rw [div_pow,one_pow,← pow_mul]
    exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ ps).mp gap)
  have test : (1 - σ) * q ≤ (2 - (1 / x ^ 9) ^ 2) * (1 - r - c * q) := by
    rw [show 1 - r = q / 2 by unfold q; ring]
    linarith only [mul_le_mul_of_nonneg_right loss pq.le,
      mul_le_mul_of_nonneg_right t pq.le, mul_nonneg (sq_nonneg (1 / x ^ 9)) (mul_pos pc pq).le]
  refine le_trans ?_ (b.trans (ENNReal.ofReal_le_ofReal ?_))
  · exact measure_mono (fun y hy => ⟨hy.1,hy.2.trans (ENNReal.ofReal_le_ofReal test)⟩)
  have pl : 0 ≤ (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (width (P.waste_nonneg pl pl) pq px pm pc enough low) pa.le) (mul_pos pc pq).le).trans_eq
  field_simp

end SquarePacking.WastedSpace.BelowInteger
