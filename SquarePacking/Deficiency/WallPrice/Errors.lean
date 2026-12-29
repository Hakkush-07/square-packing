module

public import SquarePacking.Deficiency.WallPrice.Residual
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The six error terms in the wall limit

Work with the length of the outer interval. For a fixed nonzero
jump and cutoff all remaining coefficients are constant, even
when the interval and the packing both change. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter
open scoped Topology

variable {s z D e : ℝ}

/-- Cancel the powers of e before taking any limits. In particular
the cubic term needs only e times the raw variation mass. -/
theorem normalized_error (ps : 0 < s) (pd : 0 < D) (pe : 0 < e)
    (u μ : ℝ) (len bad high resp A floor jumpFee joint travel phase L : ℝ≥0∞) :
    let p := z * s ^ 4
    let peak := ENNReal.ofReal μ * len + ENNReal.ofReal u *
      (ENNReal.ofReal (1 / 2) * high) + ENNReal.ofReal (1 + u) * floor
    let extra := ENNReal.ofReal (4 * u) * (ENNReal.ofReal (1 / 4) * (2 * resp)) + jumpFee
    residual s z D e u μ len bad high resp A floor jumpFee joint travel phase / L =
      ENNReal.ofReal (32 / (D * s ^ 4)) *
        (ENNReal.ofReal (2 * p) * (bad / L) +
          ENNReal.ofReal (p / D) * (peak / ENNReal.ofReal e / L) +
          ENNReal.ofReal (D / 8 + s ^ 2 / 2) * (ENNReal.ofReal e * extra / L) +
          ENNReal.ofReal (24 / s ^ 2) * (ENNReal.ofReal e * A / L) +
          ENNReal.ofReal (1 / s ^ 2) * (ENNReal.ofReal e * (joint + travel) / L) +
          ENNReal.ofReal (1 / 4) * (phase / L)) := by
  intro p peak extra
  have cubic : ENNReal.ofReal (2 * (e / s ^ 2) ^ 3) *
      ENNReal.ofReal (12 * (s ^ 4 / e ^ 2)) = ENNReal.ofReal (24 / s ^ 2) * ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  unfold residual
  dsimp only
  rw [← mul_assoc (ENNReal.ofReal (2 * (e / s ^ 2) ^ 3)), cubic,
    show z * s ^ 4 / (D * e) = z * s ^ 4 / D / e by ring,
    ENNReal.ofReal_div_of_pos pe,
    show D * e / 8 + s ^ 2 * e / 2 = (D / 8 + s ^ 2 / 2) * e by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ D / 8 + s ^ 2 / 2),
    show e / s ^ 2 = 1 / s ^ 2 * e by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / s ^ 2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  unfold peak extra p
  simp only [div_eq_mul_inv]
  ring

private theorem scale_zero {α : Type*} {f : Filter α} {x : α → ℝ≥0∞}
    (c : ℝ) (t : Tendsto x f (𝓝 0)) :
    Tendsto (fun i => ENNReal.ofReal c * x i) f (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) t
    (.inr ENNReal.ofReal_ne_top)

private theorem add_zero_limit {α : Type*} {f : Filter α} {x y : α → ℝ≥0∞}
    (tx : Tendsto x f (𝓝 0)) (ty : Tendsto y f (𝓝 0)) :
    Tendsto (fun i => x i + y i) f (𝓝 0) := by
  simpa only [add_zero] using tx.add ty

/-- The filter may be the iterated interval and packing limit. -/
theorem residual_limit {α : Type*} {f : Filter α} (ps : 0 < s) (pd : 0 < D)
    {e u μ : α → ℝ} (pe : ∀ᶠ i in f, 0 < e i)
    {len bad high resp A floor jumpFee joint travel phase L : α → ℝ≥0∞}
    (lost : Tendsto (fun i => bad i / L i) f (𝓝 0))
    (peak : Tendsto (fun i => (ENNReal.ofReal (μ i) * len i + ENNReal.ofReal (u i) *
        (ENNReal.ofReal (1 / 2) * high i) + ENNReal.ofReal (1 + u i) * floor i) /
          ENNReal.ofReal (e i) / L i) f (𝓝 0))
    (jump : Tendsto (fun i => ENNReal.ofReal (e i) * (ENNReal.ofReal (4 * u i) *
        (ENNReal.ofReal (1 / 4) * (2 * resp i)) + jumpFee i) / L i) f (𝓝 0))
    (coarse : Tendsto (fun i => ENNReal.ofReal (e i) * A i / L i) f (𝓝 0))
    (pair : Tendsto (fun i => ENNReal.ofReal (e i) * (joint i + travel i) / L i) f (𝓝 0))
    (fit : Tendsto (fun i => phase i / L i) f (𝓝 0)) :
    Tendsto (fun i => residual s z D (e i) (u i) (μ i) (len i) (bad i) (high i)
      (resp i) (A i) (floor i) (jumpFee i) (joint i) (travel i) (phase i) / L i) f (𝓝 0) := by
  have ab := add_zero_limit (scale_zero (2 * (z * s ^ 4)) lost)
    (scale_zero (z * s ^ 4 / D) peak)
  have abc := add_zero_limit ab (scale_zero (D / 8 + s ^ 2 / 2) jump)
  have abcd := add_zero_limit abc (scale_zero (24 / s ^ 2) coarse)
  have abcde := add_zero_limit abcd (scale_zero (1 / s ^ 2) pair)
  apply (scale_zero (32 / (D * s ^ 4)) (add_zero_limit abcde (scale_zero (1 / 4) fit))).congr'
  filter_upwards [pe] with i hi
  exact (normalized_error (z := z) ps pd hi _ _ _ _ _ _ _ _ _ _ _ _ _).symm

end SquarePacking.Deficiency.WallPrice
