module

public import SquarePacking.CubePacking.Normalization
public import SquarePacking.CubePacking.Orientation
public import SquarePacking.CubePacking.UniformCaps
public import SquarePacking.CubePacking.Deficiency

/-! # Counting with finitely many weighted horizontal planes

The geometric reduction in *Packing near an integer grid* uses the exact
area of a closed horizontal section. A test in three direction cosines and
one translation parameter then suffices for arbitrarily oriented packings.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking

/-- A lower CDF bound minus an upper CDF bound gives a lower bound for the projected
area. All bounds may include zero components. Closed sections include either endpoint. -/
theorem sectionBand_lower_of_tail_bounds {a b c x b₀ b₁ c₀ c₁ l u : ℝ}
    (hb₀ : b₀ ≤ b) (hb₁ : b ≤ b₁) (hc₀ : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hl : l ≤ x) (hu : x - a ≤ u) :
    uniformTail b₁ c₁ l - uniformTail b₀ c₀ u ≤ volume.real (sectionBand a b c x) := by
  let S := sectionBand a b c x
  let T := tailRegion b₀ c₀ u
  have cover : tailRegion b₁ c₁ l ⊆ S ∪ T := by
    rintro p ⟨hp, ht⟩
    change b₁ * p.1 + c₁ * p.2 < l at ht
    by_cases h : x - a ≤ b * p.1 + c * p.2
    · exact Or.inl ⟨hp, h, (add_le_add (mul_le_mul_of_nonneg_right hb₁ hp.1.1)
        (mul_le_mul_of_nonneg_right hc₁ hp.2.1)).trans (ht.le.trans hl)⟩
    · exact Or.inr ⟨hp, (add_le_add (mul_le_mul_of_nonneg_right hb₀ hp.1.1)
        (mul_le_mul_of_nonneg_right hc₀ hp.2.1)).trans_lt ((lt_of_not_ge h).trans_le hu)⟩
  have hrect : volume (rect 1 1) ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hS : volume S ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hrect.lt_top).ne
  have hT : volume T ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hrect.lt_top).ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS, hT⟩)
    ((measure_mono cover).trans (measure_union_le ..))
  rw [ENNReal.toReal_add hS hT] at h
  exact sub_le_iff_le_add.mpr h

variable {α : Type*} [Fintype α]

/-- An intrinsic section estimate pays one unit of mass on every tile in the container. -/
theorem UnitCube.one_le_weighted_sections_of_bands (q : UnitCube) {s : ℝ}
    (hQ : q.closedTile ⊆ container s) (z w : α → ℝ)
    (h : ∀ a b c h : ℝ, 0 ≤ c → c ≤ b → b ≤ a → a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      0 ≤ h → h + a + b + c ≤ s →
      a ≤ ∑ j, w j * volume.real (sectionBand a b c (z j - h))) :
    1 ≤ ∑ j, w j * volume.real (q.sectionAt (z j)) := by
  obtain ⟨q', hcenter, htile, hn, hs⟩ := q.exists_sorted
  let a := q'.verticalRow 0
  let b := q'.verticalRow 1
  let c := q'.verticalRow 2
  have hu : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    simpa [a, b, c, Fin.sum_univ_three] using q'.sum_sq_verticalRow
  have hcb : c ≤ b := hs (by decide : (1 : Fin 3) ≤ 2)
  have hba : b ≤ a := hs (by decide : (0 : Fin 3) ≤ 1)
  have ha : 0 < a := by
    by_contra! hzero
    have h₁ : b = 0 := le_antisymm (hba.trans hzero) (hn 1)
    have h₂ : c = 0 := le_antisymm ((hcb.trans hba).trans hzero) (hn 2)
    rw [le_antisymm hzero (hn 0), h₁, h₂] at hu; norm_num at hu
  let t := q'.center 2 - (a + b + c) / 2
  have he := q'.height_bounds_of_contained (htile ▸ hQ)
  rw [Fin.sum_univ_three] at he
  have hh := h a b c t (hn 2) hcb hba hu (by dsimp [t, a, b, c]; linarith [he.1])
    (by dsimp [t, a, b, c]; linarith [he.2])
  have area (j : α) : volume.real (q.sectionAt (z j)) =
      a⁻¹ * volume.real (sectionBand a b c (z j - t)) := by
    have hs' : q.sectionAt (z j) = q'.sectionAt (z j) := by rw [sectionAt, sectionAt, htile]
    rw [hs', q'.section_area_eq _ ha, Fin.sum_univ_three]
    congr 3
    dsimp [a, b, c, t]; ring
  simp_rw [area, mul_left_comm (w _) a⁻¹]
  rw [← Finset.mul_sum, ← div_eq_inv_mul, le_div_iff₀ ha, one_mul]
  exact hh

/-- A family of weighted planes that pays at least one on each unit cube bounds
the entire count in any strictly smaller box. -/
theorem card_le_weighted_sections {ι : Type*} [Fintype ι] {x s : ℝ}
    (P : Packing ι x) (hx : 0 ≤ x) (hxs : x < s) (z w : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (pay : ∀ q : UnitCube, q.closedTile ⊆ container s →
      1 ≤ ∑ j, w j * volume.real (q.sectionAt (z j))) :
    (Fintype.card ι : ℝ) ≤ s ^ 2 * ∑ j, w j := by
  obtain ⟨y, hy, hys, Q, dis⟩ := Packing.exists_closed_disjoint P hx hxs
  have pay' (i : ι) := pay (Q.tile i) ((Q.contained i).trans
    (Icc_subset_Icc le_rfl (fun _ => hys.le)))
  calc
    (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    _ ≤ ∑ i, ∑ j, w j * volume.real ((Q.tile i).sectionAt (z j)) :=
      Finset.sum_le_sum fun i _ => pay' i
    _ = ∑ j, w j * ∑ i, volume.real ((Q.tile i).sectionAt (z j)) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, w j * s ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((Q.sum_sectionArea_le hy dis _).trans (pow_le_pow_left₀ hy hys.le 2)) (hw j)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The rounded count bound gives the entire interval of exact minimum sides. -/
theorem minimumSide_eq_of_weighted_sections {n k : ℕ} (hk : 0 < k) (hn : n ≤ k ^ 3)
    (z w : α → ℝ) (hw : ∀ j, 0 ≤ w j) (cost : (k : ℝ) ^ 2 * ∑ j, w j < n)
    (pay : ∀ q : UnitCube, q.closedTile ⊆ container k →
      1 ≤ ∑ j, w j * volume.real (q.sectionAt (z j))) : minimumSide n = k := by
  apply (minimumSide_eq_integer_iff hk hn).mpr
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber hk)
  have h := (card_le_weighted_sections P hx hlt z w hw pay).trans_lt cost
  simp only [Fintype.card_fin] at h
  exact_mod_cast h

/-- Exact rational lower bound for one plane of a box in the verifier.
The two cuts use the upper and lower endpoints of the direction cosines. -/
def rationalBandLower (bLo bHi cLo cHi lowerCut upperCut : ℚ) : ℚ :=
  max 0 (UniformCap.formula [bHi, cHi] 0 lowerCut - UniformCap.formula [bLo, cLo] 0 upperCut)

private theorem uniformTail_rational {b c : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (t : ℚ) :
    uniformTail b c t = ((UniformCap.formula [b, c] 0 t : ℚ) : ℝ) := by
  have hw : (0 : Fin 2 → ℝ) ≤ ![(b : ℝ), (c : ℝ)] := by
    intro i; fin_cases i; exacts [Rat.cast_nonneg.mpr hb, Rat.cast_nonneg.mpr hc]
  rw [UniformCap.tail_eq_mass, UniformCap.mass_eq_formula _ hw, UniformCap.cast_formula]
  simp [List.ofFn_succ]

/-- A successful rational test at the endpoints applies to every real cube
orientation and translation enclosed by the box, including zero widths. -/
theorem rationalBandLower_le_sectionBand {a b c x : ℝ} {bLo bHi cLo cHi l u : ℚ}
    (hb : 0 ≤ bLo) (hc : 0 ≤ cLo)
    (hb₀ : (bLo : ℝ) ≤ b) (hb₁ : b ≤ bHi) (hc₀ : (cLo : ℝ) ≤ c) (hc₁ : c ≤ cHi)
    (hl : (l : ℝ) ≤ x) (hu : x - a ≤ u) :
    (rationalBandLower bLo bHi cLo cHi l u : ℝ) ≤ volume.real (sectionBand a b c x) := by
  have hb' : 0 ≤ bHi := by exact_mod_cast (Rat.cast_nonneg.mpr hb).trans (hb₀.trans hb₁)
  have hc' : 0 ≤ cHi := by exact_mod_cast (Rat.cast_nonneg.mpr hc).trans (hc₀.trans hc₁)
  have lower := sectionBand_lower_of_tail_bounds hb₀ hb₁ hc₀ hc₁ hl hu
  rw [uniformTail_rational hb' hc', uniformTail_rational hb hc] at lower
  simpa only [rationalBandLower, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff] using
    And.intro measureReal_nonneg lower

end SquarePacking.CubePacking
