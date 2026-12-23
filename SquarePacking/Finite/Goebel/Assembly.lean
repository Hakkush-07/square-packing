module

public import SquarePacking.Finite.Goebel.Average
public import SquarePacking.WastedSpace.Staircase.Bands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing the two bands

For each lattice position the lower endpoint of the stack is independent
of its height. Thus every pair (level, position) counted by the averaging
lemma can be realised simultaneously. Turning the shorter band through a
quarter turn preserves the tile orientation.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real Set WastedSpace.Staircase

private def bottom (W c s z : ℝ) := max ((c * (z + 1) - W) / s) (-s * z / c)

private def cell (W c s z : ℝ) (i : ℕ) : UnitSquare :=
  let y := bottom W c s z + i
  tileAt (arccos c) (c * z - s * y) (s * z + c * y)

private theorem coordinates {W c s z : ℝ} {i : ℕ} {p : Point}
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (hp : p ∈ (cell W c s z i).openTile) :
    z < c * p.1 + s * p.2 ∧ c * p.1 + s * p.2 < z + 1 ∧
    bottom W c s z + i < c * p.2 - s * p.1 ∧
    c * p.2 - s * p.1 < bottom W c s z + i + 1 := by
  have cos : cos (arccos c) = c := cos_arccos (by linarith) (by nlinarith)
  have sin : sin (arccos c) = s := by
    rw [sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, sqrt_sq hs.le]
  obtain ⟨u, v, hu, hu', hv, hv', x, y⟩ := inside_tile hp
  rw [cos, sin] at x y
  let Y := bottom W c s z + i
  have a : c * p.1 + s * p.2 = z + u := by
    rw [x, y]
    linear_combination (z + u) * unit
  have b : c * p.2 - s * p.1 = Y + v := by
    rw [x, y]
    unfold Y
    linear_combination (bottom W c s z + i + v) * unit
  rw [a, b]
  unfold Y
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem contained {W H c s z : ℝ} {i : ℕ}
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (fits : bottom W c s z + (i + 1 : ℝ) ≤ min (c * z / s) ((H - s * (z + 1)) / c)) :
    (cell W c s z i).openTile ⊆ box W H := by
  intro p hp
  let X := c * p.1 + s * p.2
  let Y := c * p.2 - s * p.1
  obtain ⟨x, x', y, y'⟩ := coordinates hc hs unit hp
  have lo : bottom W c s z < Y := by unfold Y; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hi : Y < min (c * z / s) ((H - s * (z + 1)) / c) := by
    unfold Y
    linarith only [fits, y']
  have px : p.1 = c * X - s * Y := by
    unfold X Y
    linear_combination -p.1 * unit
  have py : p.2 = s * X + c * Y := by
    unfold X Y
    linear_combination -p.2 * unit
  obtain ⟨a, b⟩ := max_lt_iff.mp lo
  obtain ⟨d, e⟩ := lt_min_iff.mp hi
  have l : z < X := x
  have r : X < z + 1 := x'
  exact ⟨by linarith only [px, (lt_div_iff₀ hs).mp d, mul_lt_mul_of_pos_left l hc],
    by linarith only [px, (div_lt_iff₀ hs).mp a, mul_lt_mul_of_pos_left r hc],
    by linarith only [py, (div_lt_iff₀ hc).mp b, mul_lt_mul_of_pos_left l hs],
    by linarith only [py, (lt_div_iff₀ hc).mp e, mul_lt_mul_of_pos_left r hs]⟩

private theorem separate {W c s t : ℝ} {i j : ℕ} {k l : ℤ} {p : Point}
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (hi : p ∈ (cell W c s (k - t) i).openTile)
    (hj : p ∈ (cell W c s (l - t) j).openTile) : i = j ∧ k = l := by
  obtain ⟨a, b, d, e⟩ := coordinates hc hs unit hi
  obtain ⟨f, g, h, r⟩ := coordinates hc hs unit hj
  have eq : k = l := by
    have u : k < l + 1 := by exact_mod_cast (show (k : ℝ) < l + 1 by linarith only [a, g])
    have v : l < k + 1 := by exact_mod_cast (show (l : ℝ) < k + 1 by linarith only [f, b])
    omega
  subst l
  have u : i < j + 1 := by exact_mod_cast (show (i : ℝ) < j + 1 by linarith only [d, r])
  have v : j < i + 1 := by exact_mod_cast (show (j : ℝ) < i + 1 by linarith only [h, e])
  exact ⟨by omega, rfl⟩

/-- A single band with up to q tiles in each stack. The pairs indexing
the tiles are precisely those counted by the common-shift lemma. -/
theorem band {W H c s : ℝ} {q : ℕ} (hc : 0 < c) (hs : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (height : q * c + s = H) (wide : c + q * s ≤ W) :
    Fits {0, arccos c} (box W H) (q * c * W - q * (1 + s * c - s ^ 2)) := by
  obtain ⟨t, _, count⟩ := band_count (W := W) q height
  let row (i : ℕ) := positions ((i + 1 : ℝ) * c * s)
    (c * W + s * H - 1 - (i + 1 : ℝ) * c * s) t
  let indices := (Finset.range q).sigma (α := fun _ => ℤ) row
  let f (j : ↥indices) := cell W c s (j.val.2 - t) j.val.1
  apply Fits.of_family f
  · rw [Fintype.card_coe, Finset.card_sigma, Nat.cast_sum]
    exact count
  · exact fun _ => Or.inr rfl
  · intro j
    obtain ⟨hi, hk⟩ := Finset.mem_sigma.mp j.property
    have le : (j.val.1 : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.mp hi
    obtain ⟨lo, up⟩ := mem_positions.mp hk
    apply contained hc hs unit
    exact (stack_interval hc hs unit).mpr
      ⟨by linarith [mul_le_mul_of_nonneg_right le hs.le], lo.le, up,
       by linarith [mul_le_mul_of_nonneg_right le hc.le]⟩
  · intro i j p hi hj
    obtain ⟨a, b⟩ := separate hc hs unit hi hj
    exact Subtype.ext (Sigma.ext a (heq_of_eq b))

/-- A grid of side a with two perpendicular bands, both using angle arccos c. -/
theorem square {L c s : ℝ} {a q : ℕ} (hc : 0 < c) (hs : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (height : q * c + s = L - a) (wide : c + q * s ≤ a) :
    Fits {0, arccos c} (box L L) ((L - s) ^ 2 - q * (2 + s * c - 2 * s ^ 2)) := by
  have hh : 0 ≤ L - a := height ▸ (by positivity : 0 ≤ q * c + s)
  have core := Fits.grid (by simp : (0 : ℝ) ∈ ({0, arccos c} : Set ℝ)) a a
  have short := band hc hs unit height wide
  have long := band hc hs unit height (wide.trans (show (a : ℝ) ≤ L by linarith))
  apply (Frame.assemble_square core (by linarith : L = a + (L - a)) hh short long).forget.lower
  exact le_of_eq (by linear_combination -(L + a - s) * height)

end SquarePacking.Goebel.Bands
