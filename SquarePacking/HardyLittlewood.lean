module

public import SquarePacking.HardyLittlewood.Normalization

/-! # Two columns for the centered Hardy–Littlewood maximal inequality

The input to the two theorems below is a finite integer statement. See
`byproducts/hardy-littlewood` for two external verifiers and the background.
The real-variable argument uses Yongxi Lin's strict-superlevel convention.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.HardyLittlewood

open CenteredMaximal
open scoped ENNReal

/-- Column spacing 50,000,000. Weights scale as area. -/
def twoColumn (bg : List Site) : Period where
  w := 100000000
  h := 76343180
  atoms := [⟨0, 0, 3986330677681563⟩, ⟨50000000, 0, 2442311695487237⟩]
  bg := bg
  k := 178501425
  d := 100000000

/-- Full-period cost, including the supplementary background. -/
def periodPrice : ℤ := 7634316599575140

/-- The checkers represent the background by a union of integer rectangles.
Read each unit cell of this union once, with weight one. -/
def Certificate : Prop :=
  ∃ bg : List Site, Inside 100000000 76343180 bg ∧
    (twoColumn bg).price = periodPrice ∧
    ∀ x y : ℤ, 0 ≤ x → x < 100000000 → 0 ≤ y → y < 76343180 →
      (twoColumn bg).Covered x y

/-- The exact density correction for the two-column certificate. -/
theorem square_lower (hc : Certificate) :
    ENNReal.ofReal ((227122773650525 : ℝ) / 127238609992919) ≤ weakTypeConstant 2 := by
  obtain ⟨bg, inside, price, cover⟩ := hc
  have h : (twoColumn bg).Checked := by
    refine ⟨?_, ?_, ?_, ?_, inside, ?_, cover⟩ <;> norm_num [twoColumn, Inside]
  have area : (twoColumn bg).area = 7634318000000000 := by rfl
  have lower := Period.normalized h (by rw [price]; decide) (by rw [price, area]; decide)
  rw [area, price] at lower
  norm_num [twoColumn, periodPrice] at lower ⊢
  exact lower

/-- The finite inputs imply the strict decimal used for Problem 47. -/
theorem square_decimal (hc : Certificate) :
    ENNReal.ofReal ((178501457 : ℝ) / 100000000) < weakTypeConstant 2 := by
  refine lt_of_lt_of_le ?_ (square_lower hc)
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end SquarePacking.HardyLittlewood
