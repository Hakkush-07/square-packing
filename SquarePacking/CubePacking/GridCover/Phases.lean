module

public import SquarePacking.CubePacking.GridCover.Planes

/-! # The nearly level cubes in the parallel-plane certificates

At each phase two successive planes cover the projected unit square except
for a strip of width at most one minus the largest direction cosine. Slicing
the strip along the second direction bounds its area even at arbitrarily
small positive inclinations.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking.GridPlanes

private theorem band_upper {w b c x : ℝ} (hw : 0 ≤ w) (hb : 0 < b) :
    volume.real (sectionBand w b c x) ≤ w / b := by
  have bound : volume (sectionBand w b c x) ≤ ENNReal.ofReal (w / b) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_sectionBand ..)]
    calc
      _ ≤ ∫⁻ y : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (w / b)) y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Icc (0 : ℝ) 1
        · rw [indicator_of_mem hy]
          calc
            _ ≤ volume (Icc ((x - w - c * y) / b) ((x - c * y) / b)) := by
              apply measure_mono
              intro u h
              have h' : b * u + c * y ∈ Icc (x - w) x := h.2
              exact ⟨(div_le_iff₀ hb).mpr (by linarith only [h'.1]),
                (le_div_iff₀ hb).mpr (by linarith only [h'.2])⟩
            _ = _ := by rw [Real.volume_Icc]; congr 1; ring
        · rw [indicator_of_notMem hy]
          have he : (fun u : ℝ => (u, y)) ⁻¹' sectionBand w b c x = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun _ h => hy h.1.2
          simp [he]
      _ = _ := by simp [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg hw hb.le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top bound

/-- At a given phase the only missed intrinsic coordinates lie in a band
of width at most `1 - a`. Two plane sections therefore suffice. -/
theorem phase_pair_area {a b c t : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hsum : b + c ≤ a) (ha : a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 - (1 - a) / b ≤ volume.real (sectionBand a b c t) +
      volume.real (sectionBand a b c (t + 1)) := by
  let u := if t ≤ a then t + 1 - a else 1 - a
  let S := sectionBand a b c t
  let T := sectionBand a b c (t + 1)
  let G := sectionBand (1 - a) b c u
  have cover : rect 1 1 ⊆ (S ∪ T) ∪ G := by
    intro p hp
    let v := b * p.1 + c * p.2
    have vlo : 0 ≤ v := add_nonneg (mul_nonneg hb.le hp.1.1) (mul_nonneg hc hp.2.1)
    have vhi : v ≤ b + c := by
      simpa [v] using add_le_add (mul_le_mul_of_nonneg_left hp.1.2 hb.le)
        (mul_le_mul_of_nonneg_left hp.2.2 hc)
    by_cases h₁ : v ∈ Icc (t - a) t
    · exact Or.inl (Or.inl ⟨hp, h₁⟩)
    by_cases h₂ : v ∈ Icc (t + 1 - a) (t + 1)
    · exact Or.inl (Or.inr ⟨hp, h₂⟩)
    refine Or.inr ⟨hp, ?_⟩
    change v ∈ Icc (u - (1 - a)) u
    simp only [mem_Icc, not_and_or, not_le] at h₁ h₂
    dsimp [u]
    split <;> rename_i h <;> constructor <;> rcases h₁ with h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ <;> linarith
  have sub : (S ∪ T) ∪ G ⊆ rect 1 1 :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have h := measureReal_mono (μ := volume) cover
    ((measure_mono sub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have one : volume.real (rect 1 1) = 1 := by
    rw [measureReal_def, SquarePacking.Packing.volume_rect (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  rw [one] at h
  have gap : volume.real G ≤ (1 - a) / b := band_upper (sub_nonneg.mpr ha) hb
  linarith only [h, measureReal_union_le (μ := volume) (S ∪ T) G,
    measureReal_union_le (μ := volume) S T, gap]

/-- Weighted projected area at a given bottom height. The physical weighted
section area is obtained by dividing by the largest direction cosine. -/
def bandMass (k : ℕ) (a b c h : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (100 * k + 1),
    (weight k p : ℝ) * volume.real (sectionBand a b c (p / 100 - h))

theorem bandMass_reflect (k : ℕ) (a b c h : ℝ) :
    bandMass k a b c (k - (a + b + c) - h) = bandMass k a b c h := by
  unfold bandMass
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p ≤ 100 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hw : weight k (100 * k - p) = weight k p := by
    simp only [weight, Nat.sub_sub_self hp']
    exact Nat.add_comm ..
  have he : (p : ℝ) / 100 - ((k : ℝ) - (a + b + c) - h) =
      a + b + c - (((100 * k - p : ℕ) : ℝ) / 100 - h) := by
    rw [Nat.cast_sub hp']; push_cast; ring
  simp only [Nat.add_sub_cancel]
  rw [hw, he, sectionBand_reflect]

private theorem area_for_small_tilt {a b c t : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hcb : c ≤ b) (hba : b ≤ a) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hsmall : b ≤ 1 / 1000) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    998 / 1000 ≤ volume.real (sectionBand a b c t) + volume.real (sectionBand a b c (t + 1)) := by
  have ha₀ := hb.le.trans hba
  have ha : a ≤ 1 := by nlinarith only [hu, sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  have hc₂ := pow_le_pow_left₀ hc hcb 2
  have hsum : b + c ≤ a := by
    by_contra! h
    have h₀ : a ≤ 2 / 1000 := by linarith
    nlinarith only [hu, hc₂, pow_le_pow_left₀ hb.le hsmall 2, pow_le_pow_left₀ ha₀ h₀ 2]
  have gap : 1 - a ≤ 2 * b ^ 2 := by
    nlinarith only [hu, hc₂, mul_nonneg ha₀ (sub_nonneg.mpr ha)]
  have rate : (1 - a) / b ≤ 2 / 1000 := (div_le_iff₀ hb).mpr (by
    nlinarith only [gap, mul_nonneg hb.le (sub_nonneg.mpr hsmall)])
  linarith only [rate, phase_pair_area hb hc hsum ha ht ht']

private theorem small_tilt_half {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    {a b c h : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hsmall : b ≤ 1 / 1000)
    (hh : 0 ≤ h) (half : 2 * h ≤ (k : ℝ) - 1) : 10000 ≤ bandMass k a b c h := by
  let t := ⌊100 * h⌋₊
  have hlo : (t : ℝ) ≤ 100 * h := Nat.floor_le (by positivity)
  have hhi : 100 * h < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : t ≤ 50 * (k - 1) := by
    have h : (t : ℝ) ≤ (50 : ℝ) * ↑(k - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
    exact_mod_cast h
  have paid := phase_weight_bound (j := 10 * t) hk hk' (by omega)
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 10)] at paid
  let p (r : ℕ) := t + 1 + (r + 100 - (t + 1) % 100) % 100
  let q (r : ℕ) := p r + 100
  have lo (r) : t + 1 ≤ p r := by dsimp [p]; omega
  have hi (r) : p r ≤ t + 100 := by dsimp [p]; omega
  have top (r) : q r ≤ 100 * k := by dsimp [q]; have := hi r; omega
  let area (v : ℕ) := volume.real (sectionBand a b c (v / 100 - h))
  let f (v : ℕ) := (weight k v : ℝ) * area v
  have pair (r) : 998 / 1000 ≤ area (p r) + area (q r) := by
    have hl : (t : ℝ) + 1 ≤ p r := by exact_mod_cast lo r
    have hu' : (p r : ℝ) ≤ t + 100 := by exact_mod_cast hi r
    have e : (q r : ℝ) / 100 - h = (p r : ℝ) / 100 - h + 1 := by dsimp [q]; push_cast; ring
    dsimp only [area]
    rw [e]
    exact area_for_small_tilt hc hb hcb hba hu hsmall (by linarith) (by linarith)
  have weighted (r) : (998 / 1000 : ℝ) * phaseMinimum k t r ≤ f (p r) + f (q r) := by
    have hp : phaseMinimum k t r ≤ weight k (p r) := by
      dsimp [phaseMinimum, p]; split <;> first | exact min_le_left .. | rfl
    have hq : (phaseMinimum k t r : ℝ) * area (q r) ≤ f (q r) := by
      by_cases first : p r = t + 1
      · have h' : phaseMinimum k t r ≤ weight k (q r) := by
          change (if p r = t + 1 then min _ _ else _) ≤ _
          rw [ite_eq_left first]; exact min_le_right ..
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h') measureReal_nonneg
      · have hp' : t + 2 ≤ p r := by have := lo r; omega
        have hp'' : (t : ℝ) + 2 ≤ p r := by exact_mod_cast hp'
        have ha : a ≤ 1 := by nlinarith only [hu, sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
        have above : a + b + c < (q r : ℝ) / 100 - h := by dsimp [q]; push_cast; linarith
        have empty : sectionBand a b c (q r / 100 - h) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          have left := hv.2.1
          have right : b * v.1 + c * v.2 ≤ b + c := by
            simpa using add_le_add (mul_le_mul_of_nonneg_left hv.1.1.2 hb.le)
              (mul_le_mul_of_nonneg_left hv.1.2.2 hc)
          linarith
        simp [f, area, empty]
    calc
      _ ≤ (phaseMinimum k t r : ℝ) * (area (p r) + area (q r)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pair r) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) measureReal_nonneg) hq
  have lt100 {r} (hr : r ∈ phases) : r < 100 := by simp [phases] at hr; omega
  have inj : Set.InjOn p ↑phases := by
    intro i hi' j hj eq
    have := lt100 hi'; have := lt100 hj; dsimp [p] at eq; omega
  have inj' : Set.InjOn q ↑phases := by
    intro i hi' j hj eq
    exact inj hi' hj (Nat.add_right_cancel eq)
  have dis : Disjoint (phases.image p) (phases.image q) := by
    apply Finset.disjoint_left.mpr
    intro v hv hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hq
    dsimp [q] at eq; have := hi i; have := lo j; omega
  have castPaid : (1000 : ℝ) * 10000 ≤ 998 * ↑(phaseTotal k t) := by exact_mod_cast paid
  calc
    (10000 : ℝ) ≤ 998 / 1000 * ↑(phaseTotal k t) := by linarith
    _ = ∑ r ∈ phases, 998 / 1000 * (phaseMinimum k t r : ℝ) := by
      simp [phaseTotal, Finset.mul_sum]
    _ ≤ ∑ r ∈ phases, (f (p r) + f (q r)) := Finset.sum_le_sum fun r _ => weighted r
    _ = ∑ v ∈ phases.image p ∪ phases.image q, f v := by
      rw [Finset.sum_union dis, Finset.sum_image inj, Finset.sum_image inj', Finset.sum_add_distrib]
    _ ≤ bandMass k a b c h := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (by have := top r; dsimp [q] at this; omega)
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (top r))
      · exact fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- The full nearly level branch, at every height including the top wall.
The second-largest vertical edge component can range from zero to one thousandth. -/
theorem small_tilt_band_mass {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    {a b c h : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hsmall : b ≤ 1 / 1000)
    (hh : 0 ≤ h) (htop : h + a + b + c ≤ k) : 10000 ≤ bandMass k a b c h := by
  rcases eq_or_lt_of_le (hc.trans hcb) with he | hb
  · have hc' : c = 0 := by linarith
    have ha' : a = 1 := by nlinarith [sq_nonneg (a - 1)]
    subst a; subst b; subst c
    exact axis_band_mass hk hk' hh (by linarith)
  have span : 1 ≤ a + b + c := by
    by_contra! small
    have ha := hb.le.trans hba
    have prod := mul_pos (sub_pos.mpr small) (show 0 < 1 + (a + b + c) by linarith)
    nlinarith only [prod, hu, mul_nonneg ha hb.le, mul_nonneg ha hc, mul_nonneg hb.le hc]
  by_cases half : 2 * h ≤ (k : ℝ) - (a + b + c)
  · exact small_tilt_half hk hk' hc hb hcb hba hu hsmall hh (by linarith)
  · rw [← bandMass_reflect k a b c h]
    exact small_tilt_half hk hk' hc hb hcb hba hu hsmall (by linarith) (by linarith)

/-- Only the reflected parameter range of the C++ box search remains for each
finite interval. All heights and smaller inclinations have been accounted for. -/
theorem minimumSide_eq_of_large_tilt_boxes {k n : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    (hn : firstCount k ≤ n) (hmax : n ≤ k ^ 3)
    (boxes : ∀ a b c h : ℝ, 0 ≤ c → 1 / 1000 ≤ b → c ≤ b → b ≤ a →
      a ^ 2 + b ^ 2 + c ^ 2 = 1 → 0 ≤ h → 2 * h + a + b + c ≤ k →
        10000 * a ≤ bandMass k a b c h) : minimumSide n = k := by
  apply minimumSide_eq_of_tilted_bands hk hk' hn hmax
  intro a b c h hc hb hcb hba hu hh htop
  change 10000 * a ≤ bandMass k a b c h
  rcases le_total b (1 / 1000) with small | large
  · have ha : a ≤ 1 := by nlinarith only [hu, sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
    exact (show 10000 * a ≤ 10000 by linarith).trans
      (small_tilt_band_mass hk hk' hc hcb hba hu small hh htop)
  by_cases half : 2 * h + a + b + c ≤ k
  · exact boxes a b c h hc large hcb hba hu hh half
  · rw [← bandMass_reflect k a b c h]
    exact boxes _ _ _ _ hc large hcb hba hu (by linarith) (by linarith)

end SquarePacking.CubePacking.GridPlanes
