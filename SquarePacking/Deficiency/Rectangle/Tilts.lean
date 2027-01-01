module

public import SquarePacking.Deficiency.Rectangle.Allowances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilt weights on the selected rows

Each stack uses distinct tiles. Its sum of absolute slopes is therefore
bounded by twice the raw inclination mass. The tent converts this into
a bound for the signed mean without losing a factor of the height. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

variable {m n a h j : ℕ} {Q : Packing (Fin m) n n} {D : Band Q}
  {K s T Z ζ Y : ℝ} {R : D.Room a h (h + h) Y ζ}

theorem selected_slopes (S : Selection R) (hj : j < n) :
    (S.layout.stack (j + 1)).slopes (h + h) ≤ 2 * mass D j := by
  let I := Finset.range (h + h + 1)
  let f := fun i => (Q.tile i).inclination
  have sub : I.image (S.tile j) ⊆ D.tiles j := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    exact S.mem j hj r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have bound : (∑ r ∈ I, f (S.tile j r)) ≤ mass D j := by
    rw [← Finset.sum_image (S.distinct hj)]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => (Q.tile i).inclination_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left bound zero_le_two)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  change |slope (S.array (j + 1) r)| ≤ _
  rw [S.interior hj]
  exact slope_bound ((D.angle j hj _ (S.mem j hj r (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hr)))).trans ((D.cap _ hj).trans D.small))

/-- The normalized inclination sum, taken over all tiles in the band. -/
def mean (D : Band Q) (h j : ℕ) := mass D j / h

def tilt (L : Layout n (h + h)) (ph : 0 < h) (j : ℕ) :=
  (L.arc (tent h ph) (j + 1)).tilt

structure Weighted (L : Layout n (h + h)) (ph : 0 < h) (μ : ℕ → ℝ) (s T Z : ℝ) : Prop where
  bound : ∀ j < n, |tilt L ph j| ≤ 2 * μ j
  uniform : ∀ j < n, μ j ≤ 3 * s / h
  first : (∑ j ∈ Finset.range n, μ j) ≤ 27 * T
  second : (∑ j ∈ Finset.range n, μ j ^ 2) ≤ 27 * Z / h

theorem Control.weights (c : Control D K h s T Z) (S : Selection R) (ph : 0 < h) :
    Weighted S.layout ph (mean D h) s T Z := by
  have p : (0 : ℝ) < h := by exact_mod_cast ph
  have peak {i : ℕ} (hi : i < n) := mass_peak D c.height c.width c.col hi
  constructor
  · intro j hj
    apply ((S.layout.stack _).tilt_bound (tent h ph) (tent_height h ph)).trans
    apply (mul_le_mul_of_nonneg_left (selected_slopes S hj)
      (by positivity : (0 : ℝ) ≤ 1 / h)).trans_eq
    unfold mean
    ring
  · intro j hj
    exact div_le_div_of_nonneg_right ((mass_le D hj).trans_eq c.size) p.le
  · apply le_trans _ (mul_le_mul_of_nonneg_left c.total (by norm_num : (0 : ℝ) ≤ 27))
    rw [Band.total, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (div_le_iff₀ p).mpr ((peak (Finset.mem_range.mp hj)).trans_eq (by ring))
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    c.weighted (by norm_num : (0 : ℝ) ≤ 27)) p.le)
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  unfold mean
  rw [div_pow, div_le_div_iff₀ (by positivity) p]
  have b := mul_le_mul_of_nonneg_left (peak (Finset.mem_range.mp hj)) (mass_nn D j)
  linarith only [mul_le_mul_of_nonneg_right b p.le]

theorem Weighted.tilt_energy {L : Layout n (h + h)} {ph : 0 < h} {μ : ℕ → ℝ}
    (w : Weighted L ph μ s T Z) :
    (∑ j ∈ Finset.range n, tilt L ph j ^ 2) ≤ 108 * Z / h := by
  apply le_trans _ ((mul_le_mul_of_nonneg_left w.second
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (show 4 * (27 * Z / h) = _ by ring))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have b := pow_le_pow_left₀ (abs_nonneg _) (w.bound j (Finset.mem_range.mp hj)) 2
  rw [sq_abs] at b
  linarith only [b]

end Columns

end SquarePacking.Deficiency.Rectangle
