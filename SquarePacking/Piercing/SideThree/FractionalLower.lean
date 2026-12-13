module

public import SquarePacking.Piercing.Fractional.Averaging
public import SquarePacking.Piercing.SideThree.Incidences

/-! # Fractional piercing at side three from the moving-cube incidence table -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ENNReal NNReal

namespace SquarePacking.Piercing.SideThree

open HypercubePacking

abbrev Orbits (m : Construction) := (f : Family) → Fin (copies m f) → UnitCube 3

/-- Membership includes the boundaries. Symmetry copies retain their multiplicity. -/
def hits {m : Construction} (q : Orbits m) (p : Point 3) (f : Family) : ℕ := by
  classical exact (Finset.univ.filter fun i => p ∈ (q f i).closedTile).card

/-- The remaining geometric input: the moving cubes fit, and at each fixed
point their incidence counts eventually satisfy a row of the paper's table.
The one-prism construction has no copies of the second prism. -/
def OrbitGeometry (m : Construction) : Prop :=
  ∃ q : ℕ → Orbits m, (∀ n f i, (q n f i).closedTile ⊆ container 3 3) ∧
    ∀ p ∈ container 3 3, ∀ᶠ n in atTop, FitsRegion m (hits (q n) p)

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

theorem lower_one_prism (geometry : OrbitGeometry .onePrism) :
    (225 / 13 : ℝ≥0∞) ≤ fractionalNumber 3 3 := by
  have total : ∑ j : Labels .onePrism, weight .onePrism j.1 = 14400 := by decide +kernel
  calc
    (225 / 13 : ℝ≥0∞) = 14400 / 832 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    _ ≤ _ := by simpa only [total, scale, Nat.cast_ofNat] using lower geometry

theorem lower_two_prisms (geometry : OrbitGeometry .twoPrisms) :
    (52 / 3 : ℝ≥0∞) ≤ fractionalNumber 3 3 := by
  have total : ∑ j : Labels .twoPrisms, weight .twoPrisms j.1 = 3328 := by decide +kernel
  calc
    (52 / 3 : ℝ≥0∞) = 3328 / 192 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    _ ≤ _ := by simpa only [total, scale, Nat.cast_ofNat] using lower geometry

/-- The first weighting already precludes a one-tile certificate of mass at most 17. -/
theorem mass_gt_seventeen (geometry : OrbitGeometry .onePrism) {μ : MeasureTheory.Measure (Point 3)}
    (cover : IsFractionalCover 3 μ) : 17 < μ univ := by
  refine lt_of_lt_of_le ?_ ((lower_one_prism geometry).trans cover.bound)
  rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
  norm_num

end SquarePacking.Piercing.SideThree
