module

public import SquarePacking.Finite.TileBounds

/-! # The area cut off below a horizontal chord

Every chord between the bottom and the centre contains a translate of
each lower chord. Integrating gives the cap bound, including at zero tilt.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

def chord (q : UnitSquare) (y : ℝ) : Set ℝ := (fun x => (x, y)) ⁻¹' q.closedTile

def cap (q : UnitSquare) (z : ℝ) : Set Point := q.closedTile ∩ Prod.snd ⁻¹' Iio z

private theorem compact_chord (q : UnitSquare) (y : ℝ) : IsCompact (chord q y) := by
  have he : chord q y = Prod.fst '' (q.closedTile ∩ Prod.snd ⁻¹' {y}) := by
    ext x
    constructor
    · exact fun h => ⟨(x, y), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨h, hz⟩, rfl⟩
      change z = y at hz
      subst z
      exact h
  rw [he]
  exact (q.isCompact_closedTile.inter_right
    (isClosed_singleton.preimage continuous_snd)).image continuous_fst

private theorem convex_chord (q : UnitSquare) (y : ℝ) : Convex ℝ (chord q y) := by
  intro x hx z hz a b ha hb hab
  have he : a • (x, y) + b • (z, y) = (a • x + b • z, y) := by
    ext
    · rfl
    · change a * y + b * y = y
      rw [← add_mul, hab, one_mul]
  change (a • x + b • z, y) ∈ q.closedTile
  rw [← he]
  exact q.convex_closedTile hx hz ha hb hab

private theorem opposite {q : UnitSquare} {x y : ℝ} (h : (x, y) ∈ q.closedTile) :
    (2 * q.center.1 - x, 2 * q.center.2 - y) ∈ q.closedTile := by
  have he : q.coord (2 * q.center.1 - x, 2 * q.center.2 - y) =
      (-(q.coord (x, y)).1, -(q.coord (x, y)).2) := by
    ext <;> simp only [UnitSquare.coord] <;> ring
  rw [UnitSquare.closedTile, mem_preimage, he]
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Reflect the lower chord about the centre and interpolate corresponding
endpoints. The intermediate chord contains the entire translated interval. -/
theorem chord_mono (q : UnitSquare) {y z : ℝ} (hy : y < z) (hz : z ≤ q.center.2) :
    volume (chord q y) ≤ volume (chord q z) := by
  rcases (chord q y).eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨l, hl, lo⟩ := (compact_chord q y).exists_isLeast hn
  obtain ⟨r, hr, hi⟩ := (compact_chord q y).exists_isGreatest hn
  let t := (z - y) / (2 * (q.center.2 - y))
  have hd : 0 < 2 * (q.center.2 - y) := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht'' : t * (2 * (q.center.2 - y)) = z - y := div_mul_cancel₀ _ hd.ne'
  rw [← measure_preimage_add_right volume (t * (2 * q.center.1 - l - r)) (chord q z)]
  apply measure_mono
  intro x hx
  have hmirror : l + r - x ∈ chord q y :=
    (convex_chord q y).ordConnected.out hl hr ⟨by linarith [hi hx], by linarith [lo hx]⟩
  have h := q.convex_closedTile (show (x, y) ∈ q.closedTile from hx)
    (opposite (show (l + r - x, y) ∈ q.closedTile from hmirror))
    (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  have he : (1 - t) • (x, y) +
      t • (2 * q.center.1 - (l + r - x), 2 * q.center.2 - y) =
      (x + t * (2 * q.center.1 - l - r), z) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · linarith only [ht'']
  rw [he] at h
  exact h

theorem cap_area_le (q : UnitSquare) {z w : ℝ} (hz : z ≤ q.center.2) (hw : 0 ≤ w)
    (hlo : ∀ p ∈ q.closedTile, z - w ≤ p.2) :
    volume.real (cap q z) ≤ volume.real (chord q z) * w := by
  have hm : MeasurableSet (cap q z) :=
    q.isClosed_closedTile.measurableSet.inter (measurable_snd measurableSet_Iio)
  have bound : volume (cap q z) ≤ volume (chord q z) * ENNReal.ofReal w := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    let f := (Icc (z - w) z).indicator (fun _ => volume (chord q z))
    have hf : ∫⁻ y, f y = volume (chord q z) * ENNReal.ofReal w := by
      unfold f
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
        Real.volume_Icc, sub_sub_cancel]
    rw [← hf]
    apply lintegral_mono
    intro y
    by_cases h : y ∈ Ico (z - w) z
    · have h' : y ∈ Icc (z - w) z := ⟨h.1, h.2.le⟩
      rw [show f y = _ from indicator_of_mem h' _]
      apply le_trans _ (chord_mono q h.2 hz)
      exact measure_mono fun _ hp => hp.1
    · have he : (fun x => (x, y)) ⁻¹' cap q z = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hp => h ⟨hlo _ hp.1, hp.2⟩
      simp only [he, measure_empty, zero_le]
  have hf := (compact_chord q z).measure_lt_top (μ := volume)
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne ENNReal.ofReal_ne_top) bound

end SquarePacking.Finite.SixDeletions
