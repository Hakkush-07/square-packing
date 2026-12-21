module

public import SquarePacking.Piercing.Fractional.Averaging
public import SquarePacking.Piercing.Fractional.Continuity
public import SquarePacking.Piercing.SideThree.Orbits

/-! # Fractional piercing at side three from the moving-cube incidence table -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace SquarePacking.Piercing.SideThree

open HypercubePacking

private abbrev Labels (m : Construction) := (f : Family) × Fin (copies m f)

private theorem load_eq {m : Construction} (q : Orbits m) (p : Point 3) :
    testLoad (fun j : Labels m => (weight m j.1 : ℝ≥0)) (fun j => q j.1 j.2) p =
      ((∑ f, weight m f * hits q p f : ℕ) : ℝ≥0∞) := by
  classical
  rw [testLoad, Fintype.sum_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Nat.cast_mul]
  unfold hits
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p ∈ (q f i).closedTile <;> simp [h]

private theorem lower {m : Construction} (geometry : OrbitGeometry m) :
    ((∑ j : Labels m, weight m j.1 : ℕ) : ℝ≥0∞) / scale m ≤ fractionalNumber 3 3 := by
  obtain ⟨q, inside, pointwise⟩ := geometry
  have hscale : 0 < (scale m : ℝ≥0) := by cases m <;> norm_num [scale]
  have bound := fractionalNumber_lower_of_limsup
    (w := fun j : Labels m => (weight m j.1 : ℝ≥0))
    (q := fun n j => q n j.1 j.2) (fun n j => inside n j.1 j.2) hscale
  simp only [ENNReal.coe_natCast, Nat.cast_sum] at bound ⊢
  apply bound
  intro p hp
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [pointwise p hp] with n hn
  rw [load_eq]
  exact_mod_cast hn.budget

theorem lower_one_prism :
    (225 / 13 : ℝ≥0∞) ≤ fractionalNumber 3 3 := by
  have total : ∑ j : Labels .onePrism, weight .onePrism j.1 = 14400 := by decide +kernel
  calc
    (225 / 13 : ℝ≥0∞) = 14400 / 832 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    _ ≤ _ := by simpa only [total, scale, Nat.cast_ofNat] using lower (orbitGeometry .onePrism)

theorem lower_two_prisms :
    (52 / 3 : ℝ≥0∞) ≤ fractionalNumber 3 3 := by
  have total : ∑ j : Labels .twoPrisms, weight .twoPrisms j.1 = 3328 := by decide +kernel
  calc
    (52 / 3 : ℝ≥0∞) = 3328 / 192 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    _ ≤ _ := by simpa only [total, scale, Nat.cast_ofNat] using lower (orbitGeometry .twoPrisms)

private theorem seventeen_lt_fractionalNumber : 17 < fractionalNumber 3 3 := by
  refine lt_of_lt_of_le ?_ lower_one_prism
  rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
  norm_num

/-- The first weighting already precludes a one-tile certificate of mass at most 17. -/
theorem mass_gt_seventeen {μ : MeasureTheory.Measure (Point 3)}
    (cover : IsFractionalCover 3 μ) : 17 < μ univ :=
  seventeen_lt_fractionalNumber.trans_le cover.bound

theorem tendsto_fractionalNumber_three_left :
    Tendsto (fractionalNumber 3) (𝓝[<] (3 : ℝ)) (𝓝 (fractionalNumber 3 3)) := by
  apply tendsto_fractionalNumber_left
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Choosing a new measure for each smaller box still cannot reach mass 17 near side three. -/
theorem eventually_gt_seventeen :
    ∀ᶠ L : ℝ in 𝓝[<] (3 : ℝ), 17 < fractionalNumber 3 L :=
  (tendsto_order.mp tendsto_fractionalNumber_three_left).1 _ seventeen_lt_fractionalNumber

end SquarePacking.Piercing.SideThree
