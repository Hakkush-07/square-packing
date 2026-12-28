module

public import SquarePacking.WastedSpace.BelowInteger.Board
public import SquarePacking.WastedSpace.BelowInteger.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite construction just below an integer

Choose the stack slope freely. Round the integer grid side down and
choose the stack count separately in each band. This keeps the two
intercepts in the same unit interval without an alignment condition.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger

open Staircase Block

def targetWidth (Δ z : ℝ) := (Δ + z) / (pitch z - 1)
def bandWidth (L Δ z : ℝ) := L - ⌊L - targetWidth Δ z⌋₊

variable {L Δ z S H u R g₀ U A K C D E : ℝ}

theorem band_width (room : targetWidth Δ z ≤ L) :
    bandWidth L Δ z ∈ Ico (targetWidth Δ z) (targetWidth Δ z + 1) := by
  unfold bandWidth
  exact ⟨by linarith only [Nat.floor_le (sub_nonneg.mpr room)],
    by linarith only [Nat.lt_floor_add_one (L - targetWidth Δ z)]⟩

private theorem intercept (hz : 0 < z) (small : z ≤ 1) (room : 2 * H + S * z ≤ L) :
    ∃ (J : ℕ) (χ : ℝ), χ ∈ Icc H (H + 1) ∧ L = 2 * χ + S * z + J * pitch z := by
  have pos := pitch_pos z
  have big : pitch z ≤ 2 := by nlinarith only [pitch_sq z,hz,small]
  let J := ⌊(L - (2 * H + S * z)) / pitch z⌋₊
  have le : (J : ℝ) * pitch z ≤ L - (2 * H + S * z) :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr room) pos.le))
  have hi : L - (2 * H + S * z) < (J + 1 : ℝ) * pitch z :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  exact ⟨J,(L - S * z - J * pitch z) / 2,⟨by linarith,by linarith⟩,by ring⟩

/-- The integer core and both band dimensions are chosen internally.
The same bound for end trapezoids on a unit interval works in both bands. -/
theorem two_bands (k : ℕ) (pΔ : 0 < Δ) (hz : 0 < z) (small : z ≤ 1)
    (ph : 0 ≤ H) (side : L = k - Δ) (room : targetWidth Δ z ≤ L)
    (eq : S = bandWidth L Δ z) (space : 2 * H + S * z ≤ L - S)
    (ends : ∀ χ ∈ Icc H (H + 1), Fits univ (trapezoid χ z S) (area χ z S - E)) :
    minimumWaste L ≤ 2 * L * (z + z ^ 2 / 2) + 4 * E := by
  let b := ⌊L - targetWidth Δ z⌋₊
  have split : L = b + S := by rw [eq,bandWidth]; dsimp [b]; ring
  have ts : S ∈ Ico (targetWidth Δ z) (targetWidth Δ z + 1) := eq.symm ▸ band_width room
  have p := sub_pos.mpr (pitch_gt hz)
  have ps : 0 ≤ S := (div_nonneg (add_pos pΔ hz).le p.le).trans ts.1
  have bk : (b : ℝ) ≤ k := by linarith
  let N := k - b
  have n : (N : ℝ) = S + Δ := by
    rw [Nat.cast_sub (show b ≤ k by exact_mod_cast bk)]
    linarith
  have fit : (N : ℝ) + z ≤ S * pitch z := by
    linarith only [n,(div_le_iff₀ p).mp ts.1]
  have gap : S * pitch z - N ≤ z + z ^ 2 / 2 := by
    have t : (S - 1) * (pitch z - 1) < Δ + z :=
      (lt_div_iff₀ p).mp (by linarith only [ts.2] : S - 1 < targetWidth Δ z)
    nlinarith only [t,n,pitch_sq z,sq_nonneg (pitch z - 1)]
  obtain ⟨J₁,χ₁,h₁,x⟩ := intercept hz small (show 2 * H + S * z ≤ b by linarith)
  obtain ⟨J₂,χ₂,h₂,y⟩ := intercept hz small (show 2 * H + S * z ≤ L by linarith)
  have p₁ := ph.trans h₁.1
  have p₂ := ph.trans h₂.1
  have count : (J₁ : ℝ) + J₂ ≤ 2 * L := by
    have u := mul_nonneg (Nat.cast_nonneg J₁) p.le
    have v := mul_nonneg (Nat.cast_nonneg J₂) p.le
    linarith only [u,v,x,y,p₁,p₂,split,ps,mul_nonneg ps hz.le]
  apply (board hz ps split fit p₁ p₂ x y (ends χ₁ h₁) (ends χ₂ h₂)).trans
  have nn : 0 ≤ S * pitch z - N := by linarith only [fit,hz]
  linarith only [mul_le_mul count gap nn (by linarith [Nat.cast_nonneg (α := ℝ) b])]

/-- A finite upper bound with only scalar tests. U bounds the row count,
A is the guaranteed advance, K bounds each change of slope, C bounds
one block loss and D bounds the cost at the right margin. -/
theorem upper_of_tests (k : ℕ) (pΔ : 0 < Δ) (hz : 0 < z) (small : z ≤ 1)
    (ph : 0 ≤ H) (side : L = k - Δ) (room : targetWidth Δ z ≤ L)
    (eq : S = bandWidth L Δ z) (space : 2 * H + S * z ≤ L - S)
    (hg : 0 < g₀) (large : 2 ^ 34 ≤ u) (wide : 2 * u ^ 2 ≤ R) (base : 3 * R ≤ S)
    (pa : 0 < A) (pk : 0 ≤ K) (pc : 0 ≤ C)
    (test : ∀ χ ∈ Icc H (H + 1),
      let m := initial χ z R g₀
      let j := increment m g₀
      2 ≤ m * q g₀ ∧ m + (S / A + 1) * j ≤ U ∧
        (S / A + 1) * C + leftCost u χ z R g₀ + D ≤ E ∧
        ∀ g ∈ Icc g₀ (g₀ + S / A * K),
          Rates z g j U A K C ∧ marginTest u χ z S R g₀ g U D) :
    minimumWaste L ≤ 2 * L * (z + z ^ 2 / 2) + 4 * E := by
  apply two_bands k pΔ hz small ph side room eq space
  intro χ hχ
  obtain ⟨big,cap,cost,checks⟩ := test χ hχ
  exact (end_bound hz (ph.trans hχ.1) hg large wide base pa pk pc big cap checks).lower
    (by linarith only [cost])

end SquarePacking.WastedSpace.BelowInteger
