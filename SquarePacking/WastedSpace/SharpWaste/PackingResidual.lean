module

public import SquarePacking.WastedSpace.SharpWaste.IntervalResidual
public import SquarePacking.WastedSpace.SharpWaste.WindowSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local phase estimate for the actual packing

Use section coordinates throughout. U contains just the uncovered
points needed by the radius-ten disks along the chosen paths. There
is no need to charge the full waste of the packing in every window.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def sectionHoles {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection) :=
  d.physical ⁻¹' (⋃ i, (tile i).closedTile)ᶜ

private theorem cost_density (U : Set Point) (mu : MeasurableSet U) (C : ℝ) :
    let W := fun z => U.indicator (fun _ => (2 : ℝ≥0∞)) z + ENNReal.ofReal C * localWaste U 10 z
    Measurable W ∧ (∫⁻ z, W z) = (2 + ENNReal.ofReal C * diskArea 10) * volume U := by
  intro W
  have i : Measurable (U.indicator (fun _ => (2 : ℝ≥0∞))) := measurable_const.indicator mu
  refine ⟨i.add (measurable_const.mul (measurable_localWaste U _)), ?_⟩
  unfold W
  rw [lintegral_add_left i, lintegral_indicator mu, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_localWaste, add_mul, mul_assoc]

theorem packing_residual :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ l r : ℝ} (F : TransverseFlow v t₀) {G : Set ℝ}, MeasurableSet G →
      (∀ y ∈ G, ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y) →
      (∀ y ∈ G, ∀ t ∈ Icc l r, ∀ i, F.sectionPath y t ∈ (d.sectionTile (tile i)).closedTile →
        (tile i).inclination ≤ δ / 2) →
      ∀ {U : Set Point}, MeasurableSet U →
      (∀ y ∈ G, ∀ t ∈ Icc l r, disk (F.sectionPath y t) 10 ∩ sectionHoles tile d ⊆ U) →
      ∃ D : ℝ → ℝ≥0∞, Measurable D ∧ (∫⁻ y, D y) ≤ C * volume U ∧
        ∀ y ∈ G, ∀ a ∈ Icc l r, ∀ c ∈ Icc l r,
          let H := correctedPhase F tile d (windowSource tile δ d) y
          ‖H c - H a‖ₑ ≤ D y := by
  obtain ⟨A, ha, speed⟩ := velocity_error
  obtain ⟨B, hb, angle⟩ := exists_signedField_error
  let K := (A + 4 * B) * slopeCutoffAngle
  have hk : 0 ≤ K := mul_nonneg (by positivity) slopeCutoffAngle_pos.le
  refine ⟨2 * (2 * (ENNReal.ofReal (2 * A) * diskArea 12)) +
    ENNReal.ofReal (2 * Real.pi) * (2 * (2 + ENNReal.ofReal K * diskArea 10)), ?_, ?_⟩
  · have two : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top two (ENNReal.mul_ne_top two
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (diskArea_ne_top _))),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top two
        (ENNReal.add_ne_top.mpr ⟨two, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (diskArea_ne_top _)⟩))⟩
  intro ι tile hd δ hp hs d v t₀ l r F G mg jac small U mu buf
  have half : δ / 2 ≤ slopeCutoffAngle := by linarith
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨_, _, flow⟩ := packing_flow
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  have vel (p) : ‖v p‖ ≤ 1 / 2 := by
    have n := ((field_regular hd hp hs').2.2 (d.physical p)).2
    have h : 2 * δ ≤ 1 / 2 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_le_four]
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using
      n.trans h
  obtain ⟨cf, gap⟩ := window_source_regular hd hp hs d
  let W := fun z => U.indicator (fun _ => (2 : ℝ≥0∞)) z + ENNReal.ofReal K * localWaste U 10 z
  obtain ⟨mw, mass⟩ := cost_density U mu K
  have le (y) (hy : y ∈ G) (t) (ht : t ∈ Icc l r) : let z := F.sectionPath y t
      wasteAt tile (d.physical z) ≤ (localWaste U 10 z).toReal := by
    intro z
    rw [wasteAt, ← d.localWaste_preimage_physical]
    exact ENNReal.toReal_mono (localWaste_ne_top U 10 z)
      (measure_mono (subset_inter inter_subset_left (buf y hy t ht)))
  have slope (y) (hy : y ∈ G) (t) (ht : t ∈ Icc l r) (i) :
      let z := F.sectionPath y t
      z ∈ (d.sectionTile (tile i)).closedTile →
      |-v z - Real.tan (d.sectionTile (tile i)).angle| ≤ A * (localWaste U 10 z).toReal := by
    intro z hi
    have h := small y hy t ht i hi
    rw [d.closedTile_sectionTile] at hi
    unfold v
    rw [section_tangent_error, ← slopeWeight_eq hp hs' h]
    exact (speed tile hd hp hs' i _ hi).trans (mul_le_mul_of_nonneg_left (le y hy t ht) ha.le)
  have g (y) (hy : y ∈ G) (t) (ht : t ∈ Icc l r) : let z := F.sectionPath y t
      (∀ i, z ∉ (d.sectionTile (tile i)).closedTile) →
      ENNReal.ofReal |1 + windowSource tile δ d z| ≤ W z := by
    intro z miss
    have m : z ∈ U := by
      apply buf y hy t ht
      refine ⟨show z ∈ disk z 10 by simp [disk], ?_⟩
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact miss i (by rwa [d.closedTile_sectionTile])
    unfold W
    rw [indicator_of_mem m]
    exact (ENNReal.ofReal_le_ofReal (gap z)).trans (by simp)
  have rate (y) (hy : y ∈ G) (t) (ht : t ∈ Icc l r) (i) : let z := F.sectionPath y t
      z ∈ (d.sectionTile (tile i)).openTile → let θ := (d.sectionTile (tile i)).angle
      ENNReal.ofReal |1 - Real.cos θ - (-v z) * Real.sin θ + windowSource tile δ d z| ≤ W z := by
    intro z hi θ
    have m := (d.sectionTile (tile i)).openTile_subset_closedTile hi
    have low := small y hy t ht i m
    have a := slope y hy t ht i m
    rw [d.closedTile_sectionTile] at m
    have b := (abs_abs_sub_abs_le_abs_sub ..).trans
      (angle tile hd hp hs' i _ m low)
    rw [UnitSquare.abs_signedAngle] at b
    have w := (mul_le_mul_of_nonneg_left (le y hy t ht) hb.le)
    have tilt : |θ| = (tile i).inclination := d.abs_sectionTile_angle _
    have cmp := prediction_rate_le (tilt.trans_le low |>.trans half)
      (show |abs (signedField tile δ (d.physical z))| ≤ slopeCutoffAngle by
        rw [abs_abs]; exact (signed_bound hd hp _).trans hs)
      le_rfl ENNReal.toReal_nonneg ha.le a (by rw [tilt]; exact b.trans w)
    rw [Real.cos_abs] at cmp
    apply le_trans _ (le_add_self (a := ENNReal.ofReal K * localWaste U 10 z))
    rw [← ENNReal.ofReal_toReal (localWaste_ne_top U 10 z), ← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal cmp
  obtain ⟨D, md, cost, ctrl⟩ := interval_residual F cv hd mg jac ha.le vel
    (fun y hy t ht i hi => (small y hy t ht i
      ((d.sectionTile (tile i)).openTile_subset_closedTile hi)).trans half)
    slope cf.continuous mw g rate
  refine ⟨D, md, cost.trans_eq ?_, ctrl⟩
  rw [mass]
  simp only [add_mul, mul_assoc]

end SquarePacking.WastedSpace.SharpWaste
