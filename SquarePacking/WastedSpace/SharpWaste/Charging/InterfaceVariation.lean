module

public import SquarePacking.WastedSpace.SharpWaste.Charging.TrimCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation across an interpolated staggered interface

The inputs left for a window are the two endpoint comparisons
with row sums and the bounds on the height and index shifts.
All lengths and errors use the integrated normalization.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {η p q ρ : ℝ}

theorem interface_variation (D : Interface ι η p q) (ne : 0 ≤ η)
    (pr : 0 < ρ) (small : 8 * η ≤ ρ) (hp : ρ ≤ p) (hq : ρ ≤ q) (one : p + q = 1)
    {m c l r s δ κ : ℝ} {P : ℝ → ℝ} (lr : l < r) (pm : 0 < m) (hc : 0 ≤ c)
    (lo : |m * P l - abs (D.lower - s)| ≤ δ) (hi : |m * P r - abs (D.upper - s)| ≤ δ)
    (nk : 0 ≤ κ) (sk : κ ≤ 2) (cost : 4 * D.loss s + 2 * δ ≤ κ * (ρ * c / 4))
    (φ : ℝ → ℝ) (contract : ∀ x y, |φ x - φ y| ≤ |x - y|) :
    ENNReal.ofReal m *
      eVariationOn (fun t => φ (cut (c / m) (interpolate P l r t))) (Icc l r) ≤
        ENNReal.ofReal ((2 + κ) * (1 + 24 * η / ρ) * D.area) := by
  have pos := (D.adjusted_mass ne pr small hp hq one).1
  have est : SlabEstimate ρ c (m * P l) (m * P r) ((1 + 24 * η / ρ) * D.area) δ
      (D.loss s) :=
    ⟨pr.le, by positivity, p, q, _, _, _, _, hp, hq, one, D.contact ne pr small hp hq one s,
      by rwa [abs_mul, D.unit, one_mul], by rwa [abs_mul, D.unit, one_mul]⟩
  rw [mul_assoc (2 + κ)]
  exact slab_variation lr pm hc est nk sk cost φ contract

end SquarePacking.WastedSpace.SharpWaste.Charging
