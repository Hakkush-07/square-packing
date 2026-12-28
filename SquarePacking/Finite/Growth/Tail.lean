module

public import SquarePacking.Deficiency.Effective.Tail
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Large waste on a noninteger board

The same three perimeter intervals as in effective grid deficiency suffice.
The extra Fourier cost is at most 1 / (0.995 π² N⁵). Here x = 1/N.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.Growth.Large
open Deficiency.Effective.Tail

def budget (x a : ℝ) :=
  C * (1 + x ^ 3) / 22 *
    (1.004 * C ^ 2 * x ^ 2 / (4 * 0.99 ^ 2) + 1.08 * a * x ^ 3 / (0.99 * ε))

def signed (x y H : ℝ) :=
  (1 + x ^ 3) / 2 * (1.004 * H / 0.99 ^ 2 + 1.08 * y / ((c - ε) * 0.99))

def flux (x y H : ℝ) :=
  100 * x ^ 5 + (0.502 * H / 0.03 + (1 + 2.006 * c * x ^ 2) * y / (2 * (c - ε))) * x ^ 3

def chord (x a y H : ℝ) :=
  (0.66 * x ^ 5 + 4 * x ^ 8 + 0.54 * (a / 2) ^ 2 * x ^ 2 +
    max (1.47 * a * x ^ 3 / (2 * ε))
      (a / 2 * (4 * x ^ 2 + 0.251 * H + 0.518 * 0.66 * y / (2 * (c - ε))))) /
    (0.97 * 0.66 * (0.97 - 0.66 * 0.5625))

/-- The small fractional part has a second constraint from the first
perimeter interval, valid under the trial assumption k ≥ 11 N⁸. -/
def Estimate (k r N : ℝ) : Prop :=
  ∃ a y v H : ℝ, 0 ≤ a ∧ 0 ≤ y ∧ 0 ≤ v ∧ a + y + v ≤ C ∧
    0 ≤ H ∧ H ≤ energy (1 / N) a y v + 0.103 * (1 / N) ^ 5 ∧
    (r ≤ 0.01 → y + v ≤ budget (1 / N) a ∧ k / N ^ 8 ≤ signed (1 / N) y H) ∧
    (0.01 ≤ r → r ≤ 0.97 → k / N ^ 8 ≤ flux (1 / N) y H) ∧
    (0.97 ≤ r → k / N ^ 8 ≤ chord (1 / N) a y H)

/-- A single compact triangle tested by growth_tail.py. -/
def Triangle : Prop :=
  ∀ a y v H : ℝ, 0 ≤ a → 0 ≤ y → 0 ≤ v → a + y + v ≤ C →
    0 ≤ H → H ≤ energy x₀ a y v + 0.103 * x₀ ^ 5 →
    (y + v ≤ budget x₀ a → signed x₀ y H < 11) ∧
      flux x₀ y H < 11 ∧ chord x₀ a y H < 11

theorem bound (test : Triangle) {k r N : ℝ} (hp : 0 < N) (large : 101 ≤ N ^ 3)
    (est : Estimate k r N) : k < 11 * N ^ 8 := by
  obtain ⟨a, y, v, H, ha, hy, hv, total, hH, eng, lo, mid, hi⟩ := est
  have floor : 4.65 ≤ N :=
    (pow_le_pow_iff_left₀ (by norm_num) hp.le (by decide : 3 ≠ 0)).mp (by linarith)
  have le : 1 / N ≤ x₀ := one_div_le_one_div_of_le (by norm_num) floor
  have hx : 0 < 1 / N := by positivity
  have hx' := hx.trans_le le
  have hc : 0 < c := by norm_num [c]
  have he : 0 < ε := by norm_num [ε]
  have hd : 0 < c - ε := by norm_num [c, ε]
  have hC : 0 < C := by norm_num [C]
  obtain ⟨s, f, t⟩ := test a y v H ha hy hv total hH (eng.trans
    (add_le_add (energy_le hx le ha hy hv) (by gcongr)))
  apply (div_lt_iff₀ (by positivity : 0 < N ^ 8)).mp
  rcases le_or_gt r 0.01 with h | h
  · obtain ⟨cap, side⟩ := lo h
    refine side.trans_lt (lt_of_le_of_lt ?_ (s (cap.trans ?_)))
    · unfold signed
      gcongr
    · unfold budget
      gcongr
  rcases le_or_gt r 0.97 with g | g
  · refine (mid h.le g).trans_lt (lt_of_le_of_lt ?_ f)
    unfold flux
    gcongr
  · refine (hi g.le).trans_lt (lt_of_le_of_lt ?_ t)
    have : 0 < (0.97 * 0.66 * (0.97 - 0.66 * 0.5625) : ℝ) := by norm_num
    unfold chord
    gcongr

end SquarePacking.Finite.Growth.Large
