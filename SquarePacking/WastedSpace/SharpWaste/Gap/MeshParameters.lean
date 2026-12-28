module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Choosing the stride before the board tolerance -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Real

/-- k microsteps per observation, g observations per block. The small
number ρ is an allocation inside the total b³ allowance. -/
structure GridScale (a S ρ : ℝ) (g k m : ℕ) : Prop where
  blocks : 0 < g
  stride : 0 < k
  period : 0 < m
  fine : k / (m : ℝ) ≤ ρ
  small : ρ ≤ 1 / 100
  slack : 100 * ρ ≤ (g * (k / (m : ℝ))) ^ 3
  width : 4 * ((21 * g + 20 : ℝ) * (10 * (S + 1) / m)) ≤ ρ * S
  correction : 4 * a * (1 + 384 * a) * (10 * (S + 1) / m) ≤ ρ * (k / (m : ℝ))

/-- This choice comes after fixing the stride. -/
structure GridAccuracy (a S ρ e : ℝ) (g k m : ℕ) : Prop where
  positive : 0 < e
  unit : e ≤ 1
  angle : e * (2 * √(2 * a) + 1) ≤ 2 * a * (1 / m)
  tilt : e ≤ √(2 * a) / 8
  reading : e ≤ a
  loss : k * e ≤ 10 * (S + 1) / m
  noise : k * e ≤ ρ * (k / (m : ℝ))
  arc : 2 * (g * (k / (m : ℝ))) / ((2 * g * k + 1 : ℕ) : ℝ) + m * e ≤ 1 / m
  test : m * e ≤ 10 * (S + 1) / m / 4

variable {a S ρ e : ℝ} {g k m d : ℕ}

theorem grid_scale (ps : 0 < S) (pg : 0 < g) (pd : 0 < d)
    (fine : 1 / (d : ℝ) ≤ ρ) (small : ρ ≤ 1 / 100) (slack : 100 * ρ ≤ (g / (d : ℝ)) ^ 3) :
    ∀ᶠ k : ℕ in atTop, GridScale a S ρ g k (k * d) := by
  have pr : 0 < ρ := lt_of_lt_of_le (by positivity) fine
  have grow : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    grow.eventually (eventually_ge_atTop
      (4 * ((21 * g + 20 : ℝ) * (10 * (S + 1))) / (ρ * S * d))),
    grow.eventually (eventually_ge_atTop (4 * a * (1 + 384 * a) * (10 * (S + 1)) / ρ))]
    with k pk wide tilt
  have eq : k / ((k * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  refine ⟨pg,pk,Nat.mul_pos pk pd,eq.trans_le fine,small,by rwa [eq,mul_one_div],?_,?_⟩
  · push_cast
    field_simp at wide ⊢
    linarith only [wide]
  push_cast
  field_simp at tilt ⊢
  linarith only [tilt]

theorem GridScale.accuracy (s : GridScale a S ρ g k m) (pa : 0 < a) (ps : 0 < S) :
    ∃ κ > (0 : ℝ), ∀ e ∈ Ioc (0 : ℝ) κ, GridAccuracy a S ρ e g k m := by
  have pk := s.stride
  have pm := s.period
  have pr : 0 < ρ := lt_of_lt_of_le (by positivity) s.fine
  let t := 2 * (g * (k / (m : ℝ))) / ((2 * g * k + 1 : ℕ) : ℝ)
  have lt : t < 1 / m := by
    unfold t
    push_cast
    field_simp
    linarith
  let η := 10 * (S + 1) / m
  have ph : 0 < η := by unfold η; positivity
  have δ := sub_pos.mpr lt
  let κ := min 1 (min (2 * a * (1 / m) / (2 * √(2 * a) + 1)) (min (√(2 * a) / 8)
    (min a (min (η / k) (min (ρ * (k / (m : ℝ)) / k)
      (min ((1 / m - t) / m) (η / 4 / m)))))))
  refine ⟨κ,by unfold κ; positivity,?_⟩
  intro e he
  obtain ⟨pe,le⟩ := he
  simp only [κ,le_min_iff] at le
  obtain ⟨one,angle,tilt,reading,loss,noise,arc,test⟩ := le
  refine ⟨pe,one,(le_div_iff₀ (by positivity)).mp angle,tilt,reading,
    (le_div_iff₀' (by positivity)).mp loss,(le_div_iff₀' (by positivity)).mp noise,?_,
    (le_div_iff₀' (by positivity)).mp test⟩
  exact (le_sub_iff_add_le'.mp ((le_div_iff₀' (by positivity)).mp arc))

end SquarePacking.WastedSpace.SharpWaste.Gap
