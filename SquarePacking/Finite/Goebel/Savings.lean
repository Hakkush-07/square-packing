module

public import SquarePacking.Finite.Goebel.Families
public import SquarePacking.Deficiency.Basic
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The half-unit saving over Göbel packings

Apply the three-orientation waste bound at the smaller side itself.
For a staircase without extensions, the area bound gives the matching
limit, even at counts for which the smaller integer grid suffices.
-/

@[expose] public section
noncomputable section

open Filter Real
open scoped Topology

namespace SquarePacking.Goebel

/-- A linear waste lower bound allows a reduction of almost half a unit.
The threshold here comes from the uniform three-orientation construction. -/
theorem saving_of_waste {L : ℝ} {n : ℕ} (hL : 2000 ^ 5 + 1 ≤ L)
    (waste : L - 2 ≤ L ^ 2 - n) :
    1 / 2 - 1000 * L ^ (-(2 / 5) : ℝ) ≤ L - minimumSide n := by
  have hl : 1 ≤ L := by linarith
  have lp : 0 < L := by linarith
  let e := 1000 * L ^ (-(2 / 5) : ℝ)
  have small : e ≤ 1 / 2 := by
    have big : ((2000 : ℝ) ^ 5) ^ (2 / 5 : ℝ) ≤ L ^ (2 / 5 : ℝ) :=
      rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2000)] at big
    norm_num at big
    unfold e
    rw [rpow_neg lp.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  let T := L - 1 / 2 + e
  have size : 2000 ^ 5 ≤ T := by
    have : 0 ≤ e := by unfold e; positivity
    unfold T
    linarith
  have pos : 0 ≤ T := by linarith
  have cost : minimumWaste T ≤ 1800 * L ^ (3 / 5 : ℝ) :=
    (WastedSpace.minimumWaste_three_fifths_upper size).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow pos (by unfold T; linarith) (by norm_num))
        (by norm_num))
  have scale : e * L = 1000 * L ^ (3 / 5 : ℝ) := by
    unfold e
    rw [mul_assoc, ← rpow_add_one lp.ne']
    norm_num
  have count : n ≤ packingNumber T T := by
    apply (Nat.cast_le (α := ℝ)).mp
    unfold minimumWaste at cost
    unfold T at cost ⊢
    linarith only [cost, waste, scale, sq_nonneg (e - 1 / 2),
      one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  have fit := minimumSide_le_iff.mpr ⟨pos, (nonempty_packing_iff pos pos).mpr count⟩
  change 1 / 2 - e ≤ _
  unfold T at fit
  linarith

/-- Uniform over all three families and any number of upright extensions. -/
theorem Family.saving {L : ℝ} {n : ℕ} (h : Family L n) (many : ⌊L⌋₊ ^ 2 < n)
    (hL : 2000 ^ 5 + 1 ≤ L) :
    1 / 2 - 1000 * L ^ (-(2 / 5) : ℝ) ≤ L - minimumSide n :=
  saving_of_waste hL (by linarith [h.waste many])

/-- For a base staircase the saving is bounded on both sides, with no
hypothesis about the count relative to the grid. -/
theorem staircase_saving {a b : ℕ} {L : ℝ} (h : |(a : ℝ) - b / √2| < 1)
    (side : L = a + 1 + b / √2) (hL : 2000 ^ 5 + 1 ≤ L) :
    let n := 2 * a * (a + 1) + b ^ 2
    1 / 2 - 1000 * L ^ (-(2 / 5) : ℝ) ≤ L - minimumSide n ∧
      L - minimumSide n ≤ 1 / 2 + 1 / L := by
  let t : ℝ := a - b / √2
  let n := 2 * a * (a + 1) + b ^ 2
  have cost : L ^ 2 - n = L - t * (t + 1) := by rw [side]; exact staircase_waste a b
  constructor
  · apply saving_of_waste hL
    have small : t < 1 := (abs_lt.mp h).2
    have large : -1 < t := (abs_lt.mp h).1
    change L - 2 ≤ L ^ 2 - n
    linarith only [cost, mul_pos (sub_pos.mpr small) (show 0 < t + 2 by linarith)]
  · obtain ⟨pos, ⟨P⟩⟩ := minimumSide_attained n
    have area : (n : ℝ) ≤ minimumSide n ^ 2 := by
      simpa only [sq, Fintype.card_fin] using P.card_le_area pos pos
    change L - minimumSide n ≤ _
    by_contra! large
    have lp : 0 < L := by linarith
    have diff : 1 / L < L - minimumSide n - 1 / 2 := by linarith
    have gap := (div_lt_iff₀ lp).mp diff
    have prod := mul_nonneg ((by positivity : 0 ≤ 1 / L).trans diff.le)
      (show 0 ≤ L - 1 + 2 * minimumSide n by linarith)
    linarith only [prod, gap, area, cost, sq_nonneg (t + 1 / 2)]

/-- Along every sequence of unextended staircases with sides tending
to infinity, the saving converges to exactly one half. -/
theorem staircase_limit {a b : ℕ → ℕ} {L : ℕ → ℝ}
    (h : ∀ i, |(a i : ℝ) - b i / √2| < 1)
    (side : ∀ i, L i = a i + 1 + b i / √2) (grow : Tendsto L atTop atTop) :
    Tendsto (fun i => L i - minimumSide (2 * a i * (a i + 1) + b i ^ 2)) atTop (𝓝 (1 / 2)) := by
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp grow
  have lo : Tendsto (fun i => 1 / 2 - 1000 * L i ^ (-(2 / 5) : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa only [mul_zero, sub_zero, Function.comp_def] using
      (small.const_mul 1000).const_sub (1 / 2)
  have hi : Tendsto (fun i => 1 / 2 + 1 / L i) atTop (𝓝 (1 / 2)) := by
    have inv : Tendsto (fun i => 1 / L i) atTop (𝓝 0) := by
      simp only [one_div]
      exact grow.inv_tendsto_atTop
    simpa only [add_zero] using inv.const_add (1 / 2)
  have bounds := (grow.eventually_ge_atTop (2000 ^ 5 + 1)).mono
    fun i big => staircase_saving (h i) (side i) big
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (bounds.mono fun _ e => e.1) (bounds.mono fun _ e => e.2)

end SquarePacking.Goebel
