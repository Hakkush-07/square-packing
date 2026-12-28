module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting tiles across ordinary layers, resets and caps -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.FourAngles

/-- A count to be met in the region above the current cut. The parameter v
tracks a linear cut in the ordinary layers and alternates during resets. -/
def budget (m t s W H v : ℝ) : ℝ :=
  W * H + t * H ^ 2 / 2 - s * m ^ 2 / 2 + m * v / 2

/-- Subtracting a layer and a column at the left removes H from the error.
Rounding the column down costs at most one additional tile. -/
theorem step (m t s W H v v' b d : ℝ) (tm : t * m = 1) :
    budget m t s W H v - budget m t s (W - 1 + t * d) (H - d) v' -
        (m * b + (H - d)) =
      (W - (m - 1)) * d + m * (d - b - (1 + v' - v) / 2) +
        t / 2 * (d - m) ^ 2 := by
  unfold budget
  linear_combination (d - m / 2) * tm

theorem pair (z p : ℝ) :
    let v := z + 1 + (2 - z) * p
    v - 1 + (2 + (v - 1)) * p = (1 - p ^ 2) * z + 4 * p + 2 * p ^ 2 := by
  dsimp
  ring

/-- The linear coefficient of mp is the same in both ordinary layers. -/
theorem coefficient (u e : ℝ) (side : e = 0 ∨ e = 1) :
    let φ := 2 - (1 - 2 * e) * u
    let μ := (1 - e) * φ + e
    u + e + 1 + μ - φ / 2 = 2 + u / 2 := by
  rcases side with rfl | rfl <;> dsimp <;> ring

/-- Exact ordinary-layer loss, including the width error w and the deviation
of the outgoing slope from p. No expansion of a polygonal area is needed. -/
theorem ordinary_step (m t s W H v v' b d u e p φ μ δ w σ' : ℝ)
    (tm : t * m = 1) (side : e = 0 ∨ e = 1)
    (hv : v = u + e) (hφ : φ = 2 - (1 - 2 * e) * u) (hμ : μ = (1 - e) * φ + e)
    (next : v' = v + (1 - 2 * e) + φ * p)
    (width : W = m - 1 + p * v + 4 * δ + w)
    (advance : d = b + 1 - e + μ * p + 4 * δ + σ') :
    budget m t s W H v - budget m t s (W - 1 + t * d) (H - d) v' -
        (m * b + (H - d)) =
      m * p * (2 + u / 2) + p * v * (d - m) + (4 * δ + w) * d +
        m * (4 * δ + σ' - p) + t / 2 * (d - m) ^ 2 := by
  rw [step _ _ _ _ _ _ _ _ _ tm, width, next]
  have c : v + 1 + μ - φ / 2 = 2 + u / 2 := by
    rw [hv, hμ, hφ]
    exact coefficient u e side
  linear_combination m * p * c + m * advance

/-- The reset uses v' = v + 1 or v - 1, cancelling the height offset. -/
theorem reset_step (m t s W H v b d u ε : ℝ) (tm : t * m = 1)
    (hd : d = b + u + ε) :
    budget m t s W H v - budget m t s (W - 1 + t * d) (H - d) (v + 2 * u - 1) -
        (m * b + (H - d)) =
      (W - (m - 1)) * d + m * ε + t / 2 * (d - m) ^ 2 := by
  rw [step _ _ _ _ _ _ _ _ _ tm, hd]
  ring

/-- The entry raises the origin without losing a column. -/
theorem entry (m t s W H v d j : ℝ) :
    budget m t s W H v - budget m t s (W + t * d) (H - d) v - (m - 2) * j =
      W * d + t * d ^ 2 / 2 - (m - 2) * j := by
  unfold budget
  ring

theorem cap (m t s W H v : ℝ) :
    budget m t s W H v - budget m t s W H 0 = m * v / 2 := by
  unfold budget
  ring

end SquarePacking.WastedSpace.FourAngles
