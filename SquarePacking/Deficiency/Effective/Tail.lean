module

public import SquarePacking.Deficiency.Effective.Levels
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The Fourier bound for d ≥ 101

Use the first row of the three-level argument. Writing x = 1 / N, all
scale-dependent quantities increase with x on 0 < x ≤ 1 / 4.65. Thus
one compact triangle at a single rational scale suffices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Effective

namespace Tail

def C : ℝ := 3.794
def ε : ℝ := 0.012
def c : ℝ := 0.143
def b : ℝ := 0.079
def h : ℝ := 0.65
def μ : ℝ := h * (1 - h * (1 + 1 / 9) / 2)
def w : ℝ := μ * (1 + 1.025 / 0.82) + μ ^ 2 * (1 + 1 / 9) / (4 * 0.85)
def e : ℝ := 0.502 * (1.021 * h + 0.0105 * 9)
def x₀ : ℝ := 1 / 4.65

def D (a y : ℝ) := ε * a + c ^ 2 * y / (2 * (c - ε))
def gain (x : ℝ) := 0.18 + 0.31 * (x / 9.5) + 1.35 * c * 9.5 * x
def X (x a y : ℝ) := 6.4 * (a + y) * b * gain x
def Z (x a y : ℝ) := ((0.55 + 1.2 / 33 + 1.2 * (x / 9.5)) * x + 2.04 * D a y) / (b - c * x)
def W (x a y v : ℝ) :=
  (1.6 + 6.5 * (b * x)) * C ^ 2 * c * x +
    6.4 * (a + y) * (ε * a + c * (y + v)) * x

def first (x : ℝ) :=
  0.25 * (1 / 33 + 2 * (x / 9.5)) + 0.18 * (b * x) * (2 + 66 * (x / 9.5)) +
  0.31 * (b * x) * (2 / 33 + 4 * (x / 9.5) + 66 * (x / 9.5) ^ 2) +
  1.04 * 33 * ((b * x) ^ 2 + (c * x ^ 2) ^ 2)

/-- Bound for the averaged energy divided by N^5. -/
def energy (x a y v : ℝ) :=
  (x ^ 2 + first x * y / (c - ε) +
    0.25 * C ^ 2 * ((1.65 + 6.5 * (b * x)) / 9.5 + 14 * b ^ 2 * x) +
    5.3 * C ^ 2 * c ^ 2 * x ^ 3 + gain x * W x a y v +
    1.02 * (30 + 950 * (b * x)) * D a y * x +
    v * Real.sqrt (Z x a y ^ 2 + 0.64 * X x a y * Z x a y)) / 0.995

/-- Bound for k / N^8 from the chord estimate, for normalized energy E. -/
def coefficient (x a y E : ℝ) :=
  (h * x ^ 5 + 3 * x ^ 8 + a / 2 *
    max (3 * w * x ^ 3 / (2 * ε))
      ((e * a + 9) * x ^ 2 / 2 + 0.262 * h * y / (c - ε) + 0.251 * E)) / μ

def Triangle : Prop :=
  ∀ a y v : ℝ, 0 ≤ a → 0 ≤ y → 0 ≤ v → a + y + v ≤ C →
    coefficient x₀ a y (energy x₀ a y v) < 9.5

/-- What the analytic estimates must supply from a strict compression. -/
def Estimate (d k : ℕ) : Prop :=
  ∃ N a y v E : ℝ, 0 < N ∧ N ^ 3 = d ∧ 0 ≤ a ∧ 0 ≤ y ∧ 0 ≤ v ∧ a + y + v ≤ C ∧
    E ≤ energy (1 / N) a y v ∧
    k / N ^ 8 ≤ coefficient (1 / N) a y E

theorem energy_le {x a y v : ℝ} (hx : 0 < x) (le : x ≤ x₀)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    energy x a y v ≤ energy x₀ a y v := by
  have cp : 0 < c := by norm_num [c]
  have bp : 0 < b := by norm_num [b]
  have ep : 0 < ε := by norm_num [ε]
  have ce : 0 < c - ε := by norm_num [c, ε]
  have dp : 0 ≤ D a y := by unfold D; positivity
  have den : 0 < b - c * x₀ := by norm_num [b, c, x₀]
  have xpos := hx.trans_le le
  have dx : 0 < b - c * x := by nlinarith
  have zz : 0 ≤ Z x₀ a y := by unfold Z; positivity
  have zx : 0 ≤ Z x a y := by unfold Z; positivity
  have zle : Z x a y ≤ Z x₀ a y := by
    unfold Z
    gcongr
  have gp : 0 < gain x := by unfold gain; positivity
  have gp' : 0 < gain x₀ := by unfold gain; positivity
  have gl : gain x ≤ gain x₀ := by unfold gain; gcongr
  have wp : 0 ≤ W x₀ a y v := by unfold W; positivity
  have wp' : 0 ≤ W x a y v := by unfold W; positivity
  have xp : 0 ≤ X x a y := by unfold X; positivity
  have xp' : 0 ≤ X x₀ a y := by unfold X; positivity
  have wl : W x a y v ≤ W x₀ a y v := by unfold W; gcongr
  have xl : X x a y ≤ X x₀ a y := by unfold X; gcongr
  have fl : first x ≤ first x₀ := by unfold first; gcongr
  unfold energy
  gcongr

theorem bound (test : Triangle) {d k : ℕ} (hd : 101 ≤ d) (est : Estimate d k) :
    (2 * k) ^ 3 < 19 ^ 3 * d ^ 8 := by
  obtain ⟨N, a, y, v, E, hp, cube, ha, hy, hv, total, energyBound, side⟩ := est
  have d' : (101 : ℝ) ≤ d := by exact_mod_cast hd
  have floor : 4.65 ≤ N :=
    (pow_le_pow_iff_left₀ (by norm_num) hp.le (by decide : 3 ≠ 0)).mp (by linarith)
  have le : 1 / N ≤ x₀ := one_div_le_one_div_of_le (by norm_num) floor
  have ee := energyBound.trans (energy_le (by positivity) le ha hy hv)
  have mp : 0 < μ := by norm_num [μ, h]
  have wp : 0 < w := by norm_num [w, μ, h]
  have hp' : 0 < h := by norm_num [h]
  have ep : 0 < ε := by norm_num [ε]
  have ep' : 0 < e := by norm_num [e, h]
  have scale : k / N ^ 8 < 9.5 := by
    refine side.trans_lt (lt_of_le_of_lt ?_ (test a y v ha hy hv total))
    unfold coefficient
    gcongr
  have strict : 2 * (k : ℝ) < 19 * N ^ 8 := by
    linarith [(div_lt_iff₀ (show 0 < N ^ 8 by positivity)).mp scale]
  have cubed := (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 3 ≠ 0)).mpr strict
  rw [mul_pow 19, ← pow_mul, show 8 * 3 = 3 * 8 by decide, pow_mul, cube] at cubed
  exact_mod_cast cubed

end Tail
end SquarePacking.Deficiency.Effective
