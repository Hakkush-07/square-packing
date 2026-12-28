module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingStrips
public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Choosing the stride and board size for all missing strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter

variable {S H θ a η e x E : ℝ} {g d stride : ℕ}

/-- One block pays for the two extra margins of a strip. -/
def stripFactor (H a : ℝ) (g d : ℕ) := 1 + 2 * (H + 20) * (d * a) / g

def ThinGrid (H θ a η : ℝ) (g d : ℕ) :=
  4 * ((21 * g + 20 : ℝ) * η) * stripFactor H a g d ≤ θ / 6

theorem thin_grid (H a S : ℝ) (g : ℕ) (pd : 0 < d) (pt : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, ThinGrid H θ a (10 * (S + 1) / (k * d : ℕ)) g d := by
  let c := 4 * ((21 * g + 20 : ℝ) * (10 * (S + 1))) * stripFactor H a g d
  have grow : Tendsto (fun k : ℕ => ((k * d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k pd) tendsto_id)
  filter_upwards [grow.eventually (eventually_ge_atTop (c / (θ / 6))),eventually_gt_atTop 0]
    with k large pk
  unfold ThinGrid
  rw [show 4 * ((21 * g + 20 : ℝ) * (10 * (S + 1) / (k * d : ℕ))) * stripFactor H a g d =
      c / (k * d : ℕ) by unfold c; ring]
  exact (div_le_iff₀ (by positivity)).mpr
    (((div_le_iff₀ (by positivity)).mp large).trans_eq (mul_comm ..))

theorem thin_side (H E : ℝ) (g d : ℕ) (a : ℝ) (pt : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, g / (d * a) * stripFactor H a g d ≤ θ / 6 * x ^ 12 ∧
      E ≤ θ / 6 * x ^ 6 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ((g / (d * a) * stripFactor H a g d) / (θ / 6)),
    eventually_ge_atTop (E / (θ / 6))] with x one large cheap
  constructor
  · rw [mul_comm (θ / 6)]
    exact (div_le_iff₀ (by positivity)).mp (large.trans (le_self_pow₀ one (by decide)))
  rw [mul_comm (θ / 6)]
  exact (div_le_iff₀ (by positivity)).mp (cheap.trans (le_self_pow₀ one (by decide)))

theorem thin_cost {v count cost : ℝ}
    (px : 0 < x) (pa : 0 < a) (pg : 0 < g) (pd : 0 < d) (ph : 0 ≤ H)
    (fine : ThinGrid H θ a η g d) (acc : stride * e ≤ η)
    (large : g / (d * a) * stripFactor H a g d ≤ θ / 6 * x ^ 12 ∧ E ≤ θ / 6 * x ^ 6)
    (entry : cost ≤ E * x ^ 18) (tick : |stride * v| = x ^ 12 / (d * a))
    (miss : g * |stride * v| * count ≤
      4 * sampleLoss g stride e x (η * x ^ 24) (η * x ^ 24) + g * |stride * v|) :
    g * |stride * v| * count + cost + count * (2 * (H + 20) * x ^ 12) ≤ θ / 2 * x ^ 24 := by
  let F := stripFactor H a g d
  have nf : 0 ≤ F := by unfold F stripFactor; positivity
  have replace : g * |stride * v| * count + cost + count * (2 * (H + 20) * x ^ 12) =
      g * |stride * v| * count * F + cost := by
    rw [tick]
    unfold F stripFactor
    field_simp
    ring
  rw [replace]
  apply (add_le_add (mul_le_mul_of_nonneg_right miss nf) entry).trans
  have loss := mul_le_mul_of_nonneg_right (sample_loss_le (g := g) px acc) nf
  rw [tick]
  change 4 * ((21 * g + 20 : ℝ) * η) * F ≤ θ / 6 at fine
  have side := mul_le_mul_of_nonneg_right large.1 (pow_nonneg px.le 12)
  change g / (d * a) * F * x ^ 12 ≤ _ at side
  rw [show g * (x ^ 12 / (d * a)) = g / (d * a) * x ^ 12 by ring]
  linarith only [loss,side,mul_le_mul_of_nonneg_right fine (pow_nonneg px.le 24),
    mul_le_mul_of_nonneg_right large.2 (pow_nonneg px.le 18)]

end SquarePacking.WastedSpace.SharpWaste.Gap
