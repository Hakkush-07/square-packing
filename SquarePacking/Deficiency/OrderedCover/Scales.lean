module

public import SquarePacking.Deficiency.OrderedCover.Powers
public import SquarePacking.Deficiency.OrderedCover.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choice of scales for a fixed exceptional fraction

Use powers of the board side throughout. Since E = c k^(3/8), the
path budget has order E^(-5/3) and h has order E^(5/9). Choose κ and
γ by equality in the two scalar price conditions. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

def height (k : ℕ) := ⌈power 20 k⌉₊

theorem height_order : Rate (fun k => (height k : ℝ)) 20 := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have big : 1 ≤ power 20 k := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans big)]
  unfold height
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans big)]

theorem height_large : ∀ᶠ k in atTop, 4 ≤ height k := by
  have grows : Tendsto (power 20) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < ((20 : ℤ) : ℝ) / 96)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually (eventually_ge_atTop 4)] with k hk
  exact_mod_cast hk.trans (Nat.le_ceil (power 20 k))

theorem height_weight {k : ℕ} (hk : 0 < k) :
    1 ≤ (height k : ℝ) * power (-20) k :=
  (power_cancel 20 hk).symm.trans_le
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (power_pos _ hk).le)

/-- C and A come from the strip construction, M fixes the price of
the discarded strips and p₀ sets the size of the clipped peak. -/
structure Parameters where
  C : ℝ
  A : ℝ
  M : ℝ
  p₀ : ℝ
  pc : 1 ≤ C
  pa : 0 < A
  pm : 0 < M
  pp : 0 < p₀

namespace Parameters

variable (P : Parameters)

def e (k : ℕ) := P.M * power (-60) k
def s (k : ℕ) := P.C * (height k * P.e k)
def Q (k : ℕ) := 4 * P.e k + 12 * P.A * P.s k ^ 2
def T (k : ℕ) := Real.sqrt (k * P.Q k)
def V (k : ℕ) := 4 * P.A * P.s k + P.Q k
def J (k : ℕ) := 2 * P.s k + 33 * P.s k * P.T k + 2 * P.V k + P.Q k
def W (k : ℕ) := (k + 1 : ℝ) * power (-120) k + 2 * P.J k

def totals (k : ℕ) : Totals :=
  ⟨P.s k, P.Q k, P.T k, P.V k, P.J k, P.W k, power (-20) k⟩

def p (k : ℕ) := P.p₀ * power (-60) k
def κ (k : ℕ) := 6 * (power (-20) k ^ 2 * (9 * P.s k)) * power 79 k
def γ (k : ℕ) := (1 / P.p₀) * ((P.totals k).price k (P.κ k) (power (-79) k) * power 60 k)
def error (k : ℕ) := (P.totals k).uniform (P.γ k) (power (-1) k)

theorem e_order : Rate P.e (-60) := (Rate.base _).scale P.M

theorem s_order : Rate P.s (-40) := (height_order.mul P.e_order).scale P.C

theorem Q_order : Rate P.Q (-60) :=
  (P.e_order.scale 4).add ((P.s_order.sq.scale (12 * P.A)).relax _ (by decide))

theorem T_order : Rate P.T 18 := (Rate.side.mul P.Q_order).root 18 (by decide)

theorem V_order : Rate P.V (-40) :=
  (P.s_order.scale (4 * P.A)).add (P.Q_order.relax _ (by decide))

theorem J_order : Rate P.J (-22) := by
  have travel := (P.s_order.scale 33).product P.T_order (-22) (by decide)
  have ht := ((P.s_order.scale 2).relax (-22) (by decide)).add travel
  have hv := ht.add ((P.V_order.scale 2).relax (-22) (by decide))
  exact hv.add (P.Q_order.relax (-22) (by decide))

theorem W_order : Rate P.W (-22) :=
  (((Rate.side.add ((Rate.const 1).relax 96 (by decide))).mul
    (Rate.base (-120))).relax (-22) (by decide)).add (P.J_order.scale 2)

theorem κ_order : Rate P.κ (-1) :=
  ((((Rate.base (-20)).sq.mul (P.s_order.scale 9)).scale 6).mul (Rate.base 79))

end Parameters

end SquarePacking.Deficiency.OrderedCover
