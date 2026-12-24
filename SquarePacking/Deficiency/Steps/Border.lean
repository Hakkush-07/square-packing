module

public import SquarePacking.Deficiency.Steps.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A tilted column with one shifted upright tile

The four support comparisons are uniform in the board size and clearance.
The same column is used for a single border and for joining two boards.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase

open Real

/-- Polynomial wall comparisons checked by geometry.py. -/
def ChainTest : Prop :=
  ∀ k d s c : ℝ, 2 ≤ k → 0 < d → 8 * d < 1 → 0 < s → 16 * k * s = d →
    0 < c → c ^ 2 + s ^ 2 = 1 →
    let e := s ^ 3
    let b := 1 - (1 - d) * s / 2
    0 < e ∧ e < d ∧ c + s < 1 + 2 * d ∧ 1 - 4 * d < b ∧
    0 < s * (b - 1) + (1 - e - c) * c ∧ 0 < c * (b + s - 1) - s / 2 ∧
    k - 1 < c * (k - e - b - s) + (1 / 2 + d) * s ∧ k - 1 < c * (k + 1 - e - b - s)

def wall (k d e : ℝ) (p : Point) : Prop :=
  0 < p.1 ∧ p.1 < 3 / 2 + d ∧ 1 - 4 * d < p.2 ∧ p.2 < k + 1 - e ∧
    (1 - e ≤ p.1 → 1 ≤ p.2) ∧ free p ∧ (p.1 < 1 + 2 * d ∨ k - e < p.2)

private def chainTile (c s b : ℝ) (i : ℕ) :=
  tileAt (-arccos c) 0 (b + s + i / c)

private theorem coords {c s b : ℝ} {i : ℕ} {p : Point}
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (h : p ∈ (chainTile c s b i).openTile) :
    0 < p.1 ∧ p.1 < c + s ∧ b < p.2 ∧ (p.1 - c) * c < s * (p.2 - b) ∧
      ∃ v : ℝ, 0 < v ∧ v < 1 ∧ c * (p.2 - b - s) + s * p.1 = i + v := by
  obtain ⟨x, y, hx, hx', hy, hy', px, py⟩ := inside_tile h
  rw [cos_neg, sin_neg, cos_arccos (by linarith : -1 ≤ c) (by nlinarith), sin_arccos,
    show 1 - c ^ 2 = s ^ 2 by linarith, sqrt_sq hs.le] at px py
  have up := div_nonneg (Nat.cast_nonneg (α := ℝ) i) hc.le
  rw [px, py]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, y, hy, hy', ?_⟩
  · have off := mul_nonneg hs.le up
    linear_combination hx' + (x - 1) * unit + off
  · linear_combination y * unit + div_mul_cancel₀ (i : ℝ) hc.ne'

theorem column (test : ChainTest) {k : ℕ} {d : ℝ} (hk : 2 ≤ k)
    (hd : 0 < d) (small : 8 * d < 1) :
    ∃ e : ℝ, 0 < e ∧ e < d ∧ Fit {p | wall k d e p} (k : ℝ) := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let s := d / (16 * k)
  have denom : 0 < (16 : ℝ) * k := by linarith
  have hs : 0 < s := div_pos hd denom
  have step : 16 * (k : ℝ) * s = d := mul_div_cancel₀ d denom.ne'
  have tiny : s < 1 := (div_lt_one denom).mpr (by linarith)
  let c := √(1 - s ^ 2)
  have hc : 0 < c := sqrt_pos.mpr (by nlinarith)
  have unit : c ^ 2 + s ^ 2 = 1 := by
    unfold c
    rw [sq_sqrt (by nlinarith)]
    ring
  let b := 1 - (1 - d) * s / 2
  let e := s ^ 3
  obtain ⟨he, ed, wid, low, bot, notch, cap, top⟩ := test k d s c h hd small hs step hc unit
  change 0 < e at he
  change e < d at ed
  change 0 < s * (b - 1) + (1 - e - c) * c at bot
  change 0 < c * (b + s - 1) - s / 2 at notch
  change (k : ℝ) - 1 < c * (k - e - b - s) + (1 / 2 + d) * s at cap
  change (k : ℝ) - 1 < c * (k + 1 - e - b - s) at top
  let T := {p | wall k d e p}
  let A := {p : Point | p ∈ T ∧ (1 / 2 + d ≤ p.1 → p.2 < k - e)}
  let B := {p : Point | p ∈ T ∧ 1 / 2 + d < p.1 ∧ k - e < p.2}
  have chain : Fit A ((k : ℝ) - 1) := by
    apply Fits.of_family (fun i : Fin (k - 1) => chainTile c s b i) _ (by simp)
    · intro i p hp
      obtain ⟨x, x', y, edge, v, hv, hv', eq⟩ := coords hc hs unit hp
      have idx : (i.val : ℝ) + 1 ≤ (k : ℝ) - 1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (show i.val + 1 + 1 ≤ k by omega)
      have band : 0 < c * (p.2 - b - s) + s * p.1 ∧ c * (p.2 - b - s) + s * p.1 < k - 1 :=
        ⟨by rw [eq]; positivity, by linarith only [idx, eq, hv']⟩
      have high : p.2 < k + 1 - e := by
        apply lt_of_mul_lt_mul_left _ hc.le
        linarith only [top, band.2, mul_pos hs x]
      refine ⟨⟨x, by linarith, low.trans y, high, ?_, ?_, .inl (by linarith)⟩, ?_⟩
      · intro hx
        apply le_of_mul_le_mul_left _ hs
        linarith only [bot, edge, mul_le_mul_of_nonneg_right hx hc.le]
      · rcases le_total (1 / 2) p.1 with hx|hx
        · exact .inl hx
        apply Or.inr
        apply le_of_mul_le_mul_left _ hc
        linarith only [notch, band.1, mul_le_mul_of_nonneg_left hx hs.le]
      · intro hx
        apply lt_of_mul_lt_mul_left _ hc.le
        linarith only [cap, band.2, mul_le_mul_of_nonneg_right hx hs.le]
    · intro i j p hi hj
      obtain ⟨_, _, _, _, v, hv, hv', eq⟩ := coords hc hs unit hi
      obtain ⟨_, _, _, _, u, hu, hu', eq'⟩ := coords hc hs unit hj
      exact Fin.ext (index_eq hv hv' hu hu' (eq.symm.trans eq'))
    · simp [Nat.cast_sub (show 1 ≤ k by omega)]
  have last : Fit B 1 := by
    have grid : Fit (box 1 1) 1 := by simpa using Fits.grid (A := univ) (mem_univ _) 1 1
    apply grid.move (1 / 2 + d) (k - e)
    rintro z ⟨x, x', y, y'⟩
    dsimp [B, T, wall, free]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, fun _ => by linarith,
      .inl (by linarith), .inr (by linarith)⟩, by linarith, by linarith⟩
  refine ⟨e, he, ed, ?_⟩
  have join : Fit T ((k : ℝ) - 1 + 1) :=
    chain.add last (fun _ z => z.1) (fun _ z => z.1)
      fun _ z w => (z.2 w.2.1.le).asymm w.2.2
  rwa [sub_add_cancel] at join

end SquarePacking.Deficiency.Steps
