module

public import SquarePacking.CubePacking.BoundaryArea
public import SquarePacking.CubePacking.HorizontalSlices

/-! # Compensation for an upper cap by half its cutting section

Near a vertex the projected sections nest. Near the center their area is at
least one. Between these regions we integrate the certified lower area bound
over the part of the upper half lying below the cutting plane.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking.UnitCube

private theorem upperCap_add_slab (q : UnitCube) {l u : ℝ} (h : l ≤ u) :
    volume.real (q.upperCap u) + volume.real (q.closedTile ∩ {p | p 2 ∈ Ioc l u}) =
      volume.real (q.upperCap l) := by
  let S := q.closedTile ∩ {p : Point3 | p 2 ∈ Ioc l u}
  have he : q.upperCap u ∪ S = q.upperCap l := by
    ext p
    change ((_ ∧ u < p 2) ∨ (_ ∧ l < p 2 ∧ p 2 ≤ u)) ↔ (_ ∧ l < p 2)
    constructor
    · rintro (⟨hp, hz⟩ | ⟨hp,hz,_⟩)
      · exact ⟨hp, h.trans_lt hz⟩
      · exact ⟨hp, hz⟩
    · rintro ⟨hp,hz⟩
      rcases lt_or_ge u (p 2) with hu | hu
      · exact Or.inl ⟨hp,hu⟩
      · exact Or.inr ⟨hp,hz,hu⟩
  have hd : Disjoint (q.upperCap u) S :=
    disjoint_left.mpr fun p hp hs => (not_lt_of_ge hs.2.2) hp.2
  have hm : MeasurableSet S := q.isClosed_closedTile.measurableSet.inter
    (measurableSet_Ioc.preimage (measurable_pi_apply 2))
  have hf {S : Set Point3} (h : S ⊆ q.closedTile) : volume S ≠ ⊤ :=
    ((measure_mono h).trans_lt (by simp)).ne
  rw [← he, measureReal_union hd hm (hf inter_subset_left) (hf inter_subset_left)]

private def topHeight (q : UnitCube) : ℝ := q.center 2 + (∑ j, q.verticalRow j) / 2

private theorem height_le_top (q : UnitCube) (hn : ∀ j, 0 ≤ q.verticalRow j)
    {p : Point3} (hp : p ∈ q.closedTile) : p 2 ≤ q.topHeight := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (mem_closedTile.mp hp j)).2 (hn j)
  have hh := q.height_displacement (q.coord p)
  change q.frame.symm (q.frame (p - q.center)) 2 = _ at hh
  rw [q.frame.symm_apply_apply] at hh
  change p 2 - q.center 2 = _ at hh
  rw [← Finset.sum_mul] at hs
  unfold topHeight
  linarith

private theorem section_from_top (q : UnitCube) (ha : 0 < q.verticalRow 0) (z : ℝ) :
    volume.real (q.sectionAt z) = (q.verticalRow 0)⁻¹ *
      volume.real (sectionBand (q.verticalRow 0) (q.verticalRow 1) (q.verticalRow 2)
        (q.topHeight - z)) := by
  rw [q.section_area_eq z ha, topHeight, Fin.sum_univ_three]
  set a := q.verticalRow 0
  set b := q.verticalRow 1
  set c := q.verticalRow 2
  have he : q.center 2 + (a + b + c) / 2 - z =
      a + b + c - (z - q.center 2 + (a + b + c) / 2) := by ring
  rw [he, sectionBand_reflect]

private theorem shallow_cap (q : UnitCube) (hn : ∀ j, 0 ≤ q.verticalRow j)
    {t : ℝ} (ha : 1 / 2 ≤ q.verticalRow 0) (hx : q.topHeight - t ≤ 1 / 2) :
    volume.real (q.upperCap t) ≤ volume.real (q.sectionAt t) / 2 := by
  have hpos : 0 < q.verticalRow 0 := by linarith
  by_cases ht : t ≤ q.topHeight
  · have he : q.upperCap t = q.closedTile ∩ {p | p 2 ∈ Ioc t q.topHeight} := by
      ext p
      exact ⟨fun h => ⟨h.1, h.2, q.height_le_top hn h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    have harea (z : ℝ) (hz : z ∈ Ioc t q.topHeight) :
        volume.real (q.sectionAt z) ≤ volume.real (q.sectionAt t) := by
      rw [q.section_from_top hpos z, q.section_from_top hpos t]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
      apply measureReal_mono
      · rintro p ⟨hp,hl,hu⟩
        refine ⟨hp, ?_, hu.trans (sub_le_sub_left hz.1.le _)⟩
        linarith [mul_nonneg (hn 1) hp.1.1, mul_nonneg (hn 2) hp.2.1]
      · exact ((measure_mono (inter_subset_left (s := rect 1 1))).trans_lt
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    have h := q.slab_volume_upper ht measureReal_nonneg harea
    rw [← he] at h
    linarith [mul_le_mul_of_nonneg_left hx (measureReal_nonneg (μ := volume) (s := q.sectionAt t))]
  · have he : q.upperCap t = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (not_le.mp ht).not_ge (hp.2.le.trans (q.height_le_top hn hp.1))
    rw [he, measureReal_empty]
    positivity

private theorem cap_of_sorted (q : UnitCube) (hn : ∀ j, 0 ≤ q.verticalRow j)
    (hs : Antitone q.verticalRow) {t : ℝ} (ht : q.center 2 ≤ t) :
    volume.real (q.upperCap t) ≤ volume.real (q.sectionAt t) / 2 := by
  let a := q.verticalRow 0
  let b := q.verticalRow 1
  let c := q.verticalRow 2
  let H := (a + b + c) / 2
  let A (z : ℝ) := volume.real (q.sectionAt z)
  let s := t - q.center 2
  have hu : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by simpa [Fin.sum_univ_three] using q.sum_sq_verticalRow
  have hb : 0 ≤ b := hn 1
  have hc : 0 ≤ c := hn 2
  have hba : b ≤ a := hs (show (0 : Fin 3) ≤ 1 by decide)
  have hcb : c ≤ b := hs (show (1 : Fin 3) ≤ 2 by decide)
  have ha : 1 / 2 ≤ a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a + b by linarith),
      mul_nonneg (show 0 ≤ a - c by linarith) (show 0 ≤ a + c by linarith),
      mul_pos (show 0 < 1 / 2 - a by linarith) (show 0 < 1 / 2 + a by linarith)]
  have hap : 0 < a := by linarith
  have hH : H ≤ 7 / 8 := by
    have hsq : (a + b + c) ^ 2 ≤ 3 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    dsimp [H]
    by_contra! h
    nlinarith [mul_pos (show 0 < a + b + c - 7 / 4 by linarith)
      (show 0 < a + b + c + 7 / 4 by linarith)]
  have htop : q.topHeight = q.center 2 + H := by simp [topHeight, H, a, b, c, Fin.sum_univ_three]
  by_cases hx : q.topHeight - t ≤ 1 / 2
  · exact q.shallow_cap hn ha hx
  have hnear (z : ℝ) (hl : q.center 2 ≤ z) (hr : z ≤ q.center 2 + 1 / 8) : 1 ≤ A z := by
    change 1 ≤ volume.real (q.sectionAt z)
    rw [q.section_from_top hap z, inv_mul_eq_div, le_div_iff₀ hap, one_mul]
    apply le_projected_section_area hc hcb hba hu <;> rw [htop] <;> dsimp [H] at * <;> linarith
  have hcm : volume.real (q.upperCap t) ≤ volume.real (q.upperCap (q.center 2)) := by
    refine measureReal_mono (s₁ := q.upperCap t) (s₂ := q.upperCap (q.center 2))
      (fun p h => ⟨h.1, ht.trans_lt h.2⟩) ?_
    exact ((measure_mono (inter_subset_left (s := q.closedTile))).trans_lt (by simp)).ne
  have hhalf := q.upperCap_center_eq_half
  by_cases hsmall : t ≤ q.center 2 + 1 / 8
  · change volume.real (q.upperCap t) ≤ A t / 2
    linarith [hnear t ht hsmall]
  let m := 3 / (3 + 8 * s)
  have hs₀ : 1 / 8 ≤ s := by dsimp [s]; linarith
  have hs₁ : s ≤ 3 / 8 := by dsimp [s]; linarith
  have hden : 0 < 3 + 8 * s := by linarith
  have hm : 0 ≤ m := div_nonneg (by norm_num) hden.le
  have hfar (z : ℝ) (hl : q.center 2 + 1 / 8 ≤ z) (hr : z ≤ t) : m ≤ A z := by
    let u := z - q.center 2
    have h₀ : 1 / 8 ≤ u := by dsimp [u]; linarith
    have hus : u ≤ s := sub_le_sub_right hr _
    have h₁ : u ≤ 3 / 8 := hus.trans hs₁
    have hd : 0 < 3 + 8 * u := by linarith
    have hd' : 1 / 2 ≤ H - u := by dsimp [u]; linarith
    let x := q.topHeight - z
    have hₓ : x = H - u := by dsimp [x,u]; linarith
    have hk := SectionArea.cap_tails_le hc hcb hba hu (uniformTail_bounds hb hc) h₀ h₁ hd'
    have hg := one_le_band_add_tails a b c x
    have hb₁ : (b + c - a) / 2 + u = b + c - x := by rw [hₓ]; dsimp [H]; ring
    have hb₂ : (b + c - a) / 2 - u = x - a := by rw [hₓ]; dsimp [H]; ring
    rw [hb₁, hb₂] at hk
    have hbnd : 3 * a ≤ (3 + 8 * u) * volume.real (sectionBand a b c x) :=
      hk.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)
    have hB := (div_le_iff₀ hd).mpr (by linarith only [hbnd] :
      3 * a ≤ volume.real (sectionBand a b c x) * (3 + 8 * u))
    change m ≤ volume.real (q.sectionAt z)
    rw [q.section_from_top hap z, inv_mul_eq_div, le_div_iff₀ hap]
    calc
      m * a ≤ 3 / (3 + 8 * u) * a := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hd (by linarith)) hap.le
      _ = 3 * a / (3 + 8 * u) := by ring
      _ ≤ _ := hB
  have hmidge : q.center 2 ≤ q.center 2 + 1 / 8 := by linarith
  have hmidle : q.center 2 + 1 / 8 ≤ t := by linarith
  have hI := q.slab_volume_lower hmidge (by norm_num : (0 : ℝ) ≤ 1)
    (fun z hz => hnear z hz.1.le hz.2)
  have hJ := q.slab_volume_lower hmidle hm (fun z hz => hfar z hz.1.le hz.2)
  have hsum₁ := q.upperCap_add_slab hmidge
  have hsum₂ := q.upperCap_add_slab hmidle
  have he : (3 + 8 * s) * m = 3 := by dsimp only [m]; field_simp
  have hAt := hfar t hmidle le_rfl
  change volume.real (q.upperCap t) ≤ A t / 2
  have hsum : volume.real (q.upperCap t) + 1 / 8 + m * (s - 1 / 8) ≤ 1 / 2 := by
    dsimp only [s]
    linarith only [hhalf, hI, hJ, hsum₁, hsum₂]
  linarith only [hsum, he, hAt]

/-- The volume lost above any horizontal cut at or above the center of a unit cube
is at most half the cutting - section area, with no restriction on the orientation. -/
theorem upperCap_le_half_section (q : UnitCube) {t : ℝ} (ht : q.center 2 ≤ t) :
    volume.real (q.upperCap t) ≤ volume.real (q.sectionAt t) / 2 := by
  obtain ⟨q', hcenter, htile, hn, hs⟩ := q.exists_sorted
  have h := q'.cap_of_sorted hn hs (hcenter ▸ ht)
  simpa only [upperCap, sectionAt, htile] using h

end SquarePacking.CubePacking.UnitCube
