module

public import SquarePacking.Finite.Clamping.Chords
public import SquarePacking.Finite.FineGrid.WallProfile

/-! # Mass gained by clamping a square in the fine field -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SquarePacking.Finite.FineGrid

/-- The one-dimensional envelope estimate for every position of a 23-cell window. -/
def WindowBound (weight : ℕ → ℕ → ℕ) (L : ℝ) : Prop :=
  ∀ a : ℝ, ∫⁻ z in Icc a (a + 23 / 16), wallProfile weight L z ≤ ENNReal.ofReal envelopeBound

/-- Integrate the bound on the length of each new chord. Its density is at most `E z`
on the slice at `z`, and the tangential coordinate lies in `J`. -/
private theorem sliced_bound {S : Set Point} (hS : MeasurableSet S)
    (line : ℝ → ℝ → Point) (hl : ∀ z, Measurable (line z))
    (ρ : Point → ℝ≥0∞) (E : ℝ → ℝ≥0∞) {J : Set ℝ} (hJ : MeasurableSet J) (t : ℝ)
    (len : ∀ z, volume (line z ⁻¹' S) ≤ ENNReal.ofReal |t|)
    (cap : ∀ z x, line z x ∈ S → z ∈ J ∧ ρ (line z x) ≤ E z) :
    (∫⁻ z, ∫⁻ x, S.indicator ρ (line z x)) ≤ (∫⁻ z in J, E z) * ENNReal.ofReal |t| := by
  rw [← lintegral_indicator hJ, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  let A := line z ⁻¹' S
  have hA : MeasurableSet A := hS.preimage (hl z)
  let c := J.indicator E z
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => c) x := by
      apply lintegral_mono
      intro x
      by_cases hx : line z x ∈ S
      · obtain ⟨hz, hρ⟩ := cap z x hx
        simpa only [indicator_of_mem hx, indicator_of_mem (show x ∈ A from hx), c,
          indicator_of_mem hz] using hρ
      · simp only [indicator_of_notMem hx, indicator_of_notMem (show x ∉ A from hx), le_refl]
    _ = c * volume A := by rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := mul_le_mul_right (len z) c

private theorem mem_projection {x c : ℝ} (h : |x - c| ≤ √2 / 2) :
    x ∈ Icc (c - √2 / 2) (c + √2 / 2) := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

/-- For a horizontal clamp, only the wall profile over the vertical projection contributes. -/
theorem horizontal_added_mass {L t : ℝ} (hL : 16 ≤ L) {q : UnitSquare}
    (hc : Clamped L Prod.fst q t) (ht : t ≠ 0) :
    (density L L).μ ((q.translate (t, 0)).closedTile \ q.closedTile) ≤
      (∫⁻ y in Icc (q.center.2 - √2 / 2) (q.center.2 + √2 / 2), wallProfile xWallWeight L y) *
        ENNReal.ofReal |t| := by
  have hS := (q.translate (t, 0)).isClosed_closedTile.measurableSet.diff
    q.isClosed_closedTile.measurableSet
  change (volume.withDensity (value L L)) _ ≤ _
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod_symm' _ ((measurable_value L L).indicator hS)]
  apply sliced_bound hS (fun y x => (x, y)) (fun _ => measurable_id.prodMk measurable_const)
    _ _ measurableSet_Icc t (horizontal_chord_gain q t)
  intro y x hp
  have hm : (x - t, y) ∈ q.closedTile := by
    simpa using (q.mem_closedTile_translate (t, 0) (x, y)).mp hp.1
  refine ⟨mem_projection (offset_le_half_diagonal hm).2, value_le_xWall hL ?_⟩
  simpa using hc.depth_le ht (fun _ h => (offset_le_half_diagonal h).1) hm

/-- For a vertical clamp the tangential profile is read along the horizontal projection. -/
theorem vertical_added_mass {L t : ℝ} (hL : 16 ≤ L) {q : UnitSquare}
    (hc : Clamped L Prod.snd q t) (ht : t ≠ 0) :
    (density L L).μ ((q.translate (0, t)).closedTile \ q.closedTile) ≤
      (∫⁻ x in Icc (q.center.1 - √2 / 2) (q.center.1 + √2 / 2), wallProfile yWallWeight L x) *
        ENNReal.ofReal |t| := by
  have hS := (q.translate (0, t)).isClosed_closedTile.measurableSet.diff
    q.isClosed_closedTile.measurableSet
  change (volume.withDensity (value L L)) _ ≤ _
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_value L L).indicator hS).aemeasurable]
  apply sliced_bound hS (fun x y => (x, y)) (fun _ => measurable_const.prodMk measurable_id)
    _ _ measurableSet_Icc t (vertical_chord_gain q t)
  intro x y hp
  have hm : (x, y - t) ∈ q.closedTile := by
    simpa using (q.mem_closedTile_translate (0, t) (x, y)).mp hp.1
  refine ⟨mem_projection (offset_le_half_diagonal hm).1, value_le_yWall hL ?_⟩
  simpa using hc.depth_le ht (fun _ h => (offset_le_half_diagonal h).2) hm

private theorem projection_bound {weight : ℕ → ℕ → ℕ} {L : ℝ}
    (hw : WindowBound weight L) (c : ℝ) :
    ∫⁻ z in Icc (c - √2 / 2) (c + √2 / 2), wallProfile weight L z ≤ ENNReal.ofReal envelopeBound :=
  (lintegral_mono' (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl
    (by linarith [diagonal_lt_window]))) le_rfl).trans (hw (c - √2 / 2))

private theorem mass_gain (D : Density) (q r : UnitSquare) (t : ℝ)
    (h : D.μ (r.closedTile \ q.closedTile) ≤ ENNReal.ofReal envelopeBound * ENNReal.ofReal |t|) :
    D.mass r ≤ D.mass q + envelopeBound * |t| := by
  have hd := le_measureReal_sdiff (μ := D.μ) (s₁ := r.closedTile) (s₂ := q.closedTile)
    (measure_ne_top_of_subset (subset_univ _) D.finite)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num [envelopeBound] : 0 ≤ envelopeBound),
    ENNReal.toReal_ofReal (abs_nonneg t)] at hb
  change D.μ.real (r.closedTile \ q.closedTile) ≤ envelopeBound * |t| at hb
  unfold Density.mass
  linarith

/-- Bounds on the two one-dimensional profiles imply both signed clamp estimates
for the measure built from the fine table. -/
theorem wallGains_of_window_bounds {L : ℝ} (hL : 16 ≤ L)
    (hx : WindowBound xWallWeight L) (hy : WindowBound yWallWeight L) :
    WallGains L (density L L) := by
  constructor
  · intro q t hc
    by_cases ht : t = 0
    · subst t
      simp [UnitSquare.translate, show ((0, 0) : Point) = 0 from rfl]
    apply mass_gain
    exact (horizontal_added_mass hL hc ht).trans
      (mul_le_mul_left (projection_bound hx q.center.2) _)
  · intro q t hc
    by_cases ht : t = 0
    · subst t
      simp [UnitSquare.translate, show ((0, 0) : Point) = 0 from rfl]
    apply mass_gain
    exact (vertical_added_mass hL hc ht).trans
      (mul_le_mul_left (projection_bound hy q.center.1) _)

end SquarePacking.Finite.FineGrid
