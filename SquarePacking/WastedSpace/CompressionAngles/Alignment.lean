module

public import SquarePacking.WastedSpace.CompressionAngles.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Aligned cuts and the change of slope at an end wall -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

/-- The active slabs form exactly the prefix ending before this ceiling.
In particular the formula respects integral ties at both endpoints. -/
theorem active_iff {P A : ℝ} (hp : 0 < P) (i j : ℤ) :
    ⌊A + i / P⌋ ≤ j ↔ i < ⌈P * (j + 1 - A)⌉ := by
  rw [← Int.lt_add_one_iff, Int.floor_lt, Int.lt_ceil, Int.cast_add, Int.cast_one]
  constructor
  · intro h
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp (by linarith)
  · intro h
    rw [mul_comm] at h
    linarith [(div_lt_iff₀ hp).mpr h]

/-- A single phase works for all rows between the first and the last
base levels. Here 1+e is the slab spacing and u = p − Pe the new slope. -/
theorem aligned_cut {P e : ℝ} (he : 0 ≤ e) (small : e < 1)
    (p A ξ X : ℝ) :
    let u := p - P * e
    ∃ F ∈ Set.Ico X (X + 1), ∀ j : ℤ,
      let r := ⌈P * (j + 1 - A)⌉
      let L := F - (j + 1) * u - (ξ + r * (1 + e) - j * p)
      Int.fract L ≤ e := by
  intro u
  let phase := ξ + u + P * e * (1 - A) + e
  let n := ⌈X - phase⌉
  refine ⟨phase + n, ⟨?_, ?_⟩, ?_⟩
  · linarith [show X - phase ≤ (n : ℝ) from Int.le_ceil _]
  · linarith [show (n : ℝ) < X - phase + 1 from Int.ceil_lt_add_one _]
  intro j r L
  let t := P * (j + 1 - A)
  have lo : t ≤ (r : ℝ) := Int.le_ceil _
  have hi : (r : ℝ) < t + 1 := Int.ceil_lt_add_one _
  have eq : L = e * (1 - ((r : ℝ) - t)) + ((n - r : ℤ) : ℝ) := by
    unfold L phase u t
    push_cast
    ring
  have l := mul_nonneg he (by linarith : 0 ≤ 1 - ((r : ℝ) - t))
  have h := mul_le_of_le_one_right he (by linarith : 1 - ((r : ℝ) - t) ≤ 1)
  rw [eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨l, h.trans_lt small⟩]
  exact h

/-- The width paid to use the nominal tilt p on a wall of slope ν
absorbs the discrepancy throughout a block of height at most 4M. -/
theorem slope_transfer {p ν M w x y : ℝ} (h : ν ≤ p) (top : y ≤ 4 * M)
    (side : x - p * y ≤ w) : x - ν * y ≤ w + 4 * M * (p - ν) := by
  linarith only [side, mul_le_mul_of_nonneg_right top (sub_nonneg.mpr h)]

/-- With the actual slope in the ceiling rule, the width resets in
one step, even though tile directions use the larger nominal slope.
T is the dividing height and S is the sine of the wall angle. -/
theorem wall_step {ν M T S s w₀ w : ℝ} (hv : 0 < ν) (hl : 1 ≤ ν * M)
    (hu : ν * M ≤ 1 + ν) (width : w ∈ Set.Ico w₀ (w₀ + ν))
    (lo : M + 1 ≤ T + 4 * S + 2 * s) (hi : T + 4 * S + 2 * s ≤ M + 3) :
    let r := ⌈(2 + w₀ - w) / ν - T - 4 * S - 2 * s⌉
    M - 6 ≤ (r : ℝ) ∧ (r : ℝ) ≤ M ∧
    w - 2 + ν * (T + r + 4 * S + 2 * s) ∈ Set.Ico w₀ (w₀ + ν) := by
  intro r
  have reset := Staircase.width_reset ν w₀ w T S s hv
  change w - 2 + ν * (T + r + 4 * S + 2 * s) ∈ Set.Ico w₀ (w₀ + ν) at reset
  refine ⟨le_of_mul_le_mul_left ?_ hv, le_of_mul_le_mul_left ?_ hv, reset⟩
  · linarith only [width.2, reset.1, hu, mul_le_mul_of_nonneg_left hi hv.le]
  · linarith only [width.1, reset.2, hl, mul_le_mul_of_nonneg_left lo hv.le]

end SquarePacking.WastedSpace.CompressionAngles
