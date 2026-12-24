module

public import SquarePacking.Finite.Goebel.Variable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One fixed tilt for every sufficiently large grid

The perturbation of 3/Δ makes the side bound strict without increasing
the starting index. Both coordinates of the tilt use the same square root.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real WastedSpace.Staircase

private theorem coordinates {q H c s : ℝ} (cp : 0 < c) (sp : 0 < s) (hi : H < q)
    (unit : c ^ 2 + s ^ 2 = 1) (wall : q * c + s = H) :
    c = (q * H - √(q ^ 2 + 1 - H ^ 2)) / (q ^ 2 + 1) ∧
    s = (H + q * √(q ^ 2 + 1 - H ^ 2)) / (q ^ 2 + 1) := by
  have sign : 0 ≤ q * s - c := by
    apply nonneg_of_mul_nonneg_left _ sp
    linarith only [mul_lt_mul_of_pos_right (wall.trans_lt hi) (show 0 < 1 + c by positivity),
      congrArg (fun v => q * v) unit, sp]
  have root : √(q ^ 2 + 1 - H ^ 2) = q * s - c := by
    rw [← wall, ← sqrt_sq sign]
    congr 1
    linear_combination -(q ^ 2 + 1) * unit
  rw [root, ← wall]
  constructor <;> rw [eq_div_iff (by positivity)] <;> ring

private theorem perturb {u α : ℝ} (hu : 3 < u) (ha : 0 < α) (ha' : α < 2) :
    let t := u + α / (3 * (u + 1) ^ 2)
    u < t ∧ t ^ 3 < u ^ 3 + α := by
  intro t
  have up : 0 < u := by linarith
  have lt : u < t := lt_add_of_pos_right _ (by positivity)
  have upper : t < u + 1 := by
    apply add_lt_add_right
    rw [div_lt_one (by positivity)]
    nlinarith
  have eq : (t - u) * (3 * (u + 1) ^ 2) = α := by
    unfold t
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  have cost : t ^ 2 + t * u + u ^ 2 < 3 * (u + 1) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right upper up]
  exact ⟨lt, by linarith only [eq, mul_lt_mul_of_pos_left cost (sub_pos.mpr lt)]⟩

/-- An explicit common orientation pair and a strict common offset. The
integer k is chosen only after the offset, height and tilt coordinates. -/
theorem fixed_tilt {α Δ : ℝ} (ha : 0 < α) (hd : 0 < Δ) (room : α / 2 + Δ < 1) :
    let t₀ := 3 / Δ
    let t := t₀ + α / (3 * (t₀ + 1) ^ 2)
    let h := α / 2 + 3 / t
    let q := (⌈t ^ 2 / 2⌉₊ : ℝ)
    let H := q - 1 + h
    let B := q ^ 2 + 1 - H ^ 2
    let c := (q * H - √B) / (q ^ 2 + 1)
    let s := (H + q * √B) / (q ^ 2 + 1)
    0 < h ∧ h < α / 2 + Δ ∧ 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧
      ∀ k : ℕ, ⌈27 / (2 * Δ ^ 3)⌉₊ ≤ k →
        Fits {0, arccos c} (box (k + h) (k + h)) (↑(k ^ 2 + ⌊α * k⌋₊ : ℕ) : ℝ) := by
  intro t₀ t h q H B c s
  have start : 3 < t₀ := (lt_div_iff₀ hd).mpr (by linarith)
  obtain ⟨lt, cube⟩ := perturb start ha (by linarith)
  have tp : 0 < t := by linarith
  have slack : 3 / t < Δ := by
    rw [div_lt_iff₀ tp, mul_comm]
    exact (div_lt_iff₀ hd).mp lt
  have hp : 0 < h := by unfold h; positivity
  have short : h < α / 2 + Δ := add_lt_add_right slack _
  have step : α / 2 + 3 * (1 / t) = h := by unfold h; ring
  have tr : t * (1 / t) = 1 := mul_one_div_cancel tp.ne'
  obtain ⟨u, v, up, vp, unit, wall, fit⟩ :=
    common_stacks tr (by positivity) (half_pos ha).le (by rw [step]; linarith)
  rw [step] at wall
  have high : H < q := by unfold H; linarith
  obtain ⟨cu, sv⟩ : u = c ∧ v = s := coordinates up vp high unit wall
  rw [← cu, ← sv]
  refine ⟨hp, short, up, vp, unit, ?_⟩
  intro k hk
  have base : 27 / (2 * Δ ^ 3) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have big : t ^ 3 ≤ 2 * ((k : ℝ) + α / 2) := by
    have id : t₀ ^ 3 = 2 * (27 / (2 * Δ ^ 3)) := by unfold t₀; rw [div_pow]; ring
    linarith only [id, base, cube]
  have count := fit k big
  rw [add_assoc, step] at count
  apply count.lower
  push_cast
  linarith only [Nat.floor_le (show 0 ≤ α * (k : ℝ) by positivity), sq_nonneg α]

end SquarePacking.Goebel.Bands
