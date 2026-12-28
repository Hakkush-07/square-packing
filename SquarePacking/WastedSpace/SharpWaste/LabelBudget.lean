module

public import SquarePacking.WastedSpace.SharpWaste.IncomingCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One incoming budget for all heights

Fix an arbitrary finite horizon enclosing the region of interest.
The cost is independent of the horizon and of the cap. The same
function pays for distortion, tilt, travel speed and phase error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type} {v : Point → ℝ} {s : ℝ}

structure EntryBudget (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (F : TransverseFlow v s) (r : ℝ) (D : ℝ → ℝ) : Prop where
  measurable : Measurable D
  integrable : Integrable D
  nonneg : ∀ y, 0 ≤ D y
  density : ∀ y, labelMass F (windowDensity tile ∘ d.physical) s r y ≤ D y
  jac : ∀ y, ∀ t ∈ Icc s r, |F.jacobian t y - 1| ≤ D y
  low : ∀ y, D y ≤ δ / 2 → ∀ t ∈ Icc s r,
    let p := d.physical (F.sectionPath y t)
    ‖capField tile δ p‖ ≤ D y ∧ |capVelocity tile δ p| ≤ D y ∧
    (∀ i, p ∈ (tile i).closedTile → (tile i).inclination ≤ D y) ∧
    pathResidual (phaseSection tile d s) (phaseSection tile d t) (F.position t)
      (sourceIntegral F t (windowSource tile δ d)) y ≤ D y

theorem label_budget :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s), s ≤ -1 → 0 ≤ r →
      ∃ D, EntryBudget tile δ d F r D ∧ (∫ y, D y) ≤ C * P.waste := by
  obtain ⟨A, ha, tilt⟩ := path_tilt
  obtain ⟨B, hb, residual⟩ := path_residual
  let M := (diskArea 200).toReal
  refine ⟨(A + 1) * M + B + 1, by unfold M; positivity, ?_⟩
  intro n L P hl δ hp hs d tile v s r F start finish
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have half : δ / 2 ≤ 1 / 2 := by linarith [Real.pi_le_four]
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨_, _, flow⟩ := packing_flow
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  have sr : s ≤ r := by linarith
  have anchor := left_mem_Icc.mpr sr
  let w := windowDensity tile ∘ d.physical
  let m := labelMass F w s r
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have nm (y) : 0 ≤ m y := labelMass_nonneg F nw s r y
  obtain ⟨iw, mass⟩ := direction_density_mass P hl d
  obtain ⟨im, eq⟩ := section_mass F cv cw nw iw sr
  have cost : (∫ y, m y) ≤ M * P.waste :=
    eq.trans_le ((setIntegral_le_integral iw (ae_of_all _ nw)).trans_eq mass)
  let G := {y | A * m y ≤ δ / 2}
  have mg : MeasurableSet G :=
    (isClosed_le (continuous_const.mul (continuous_labelMass F cv cw sr))
      continuous_const).measurableSet
  have est := tilt tile hd hp hs' d F (by linarith) anchor
  have jac (y) (hy : y ∈ G) (t) (ht : t ∈ Icc s r) : 1 / 2 ≤ F.jacobian t y := by
    have h : A * m y ≤ 1 / 2 := le_trans hy half
    linarith [(abs_le.mp (((est y).1 t ht).trans h)).1]
  have small (y) (hy : y ∈ G) (t) (ht : t ∈ Icc s r) :
      let p := d.physical (F.sectionPath y t)
      ‖capField tile δ p‖ ≤ A * m y ∧ |capVelocity tile δ p| ≤ A * m y ∧
        ∀ i, p ∈ (tile i).closedTile → (tile i).inclination ≤ A * m y := by
    have e := (est y).2 (le_trans hy half) t ht
    obtain ⟨h1, h2⟩ := empty_entry P hl hp hs' d start y
    change capField tile δ (d.physical (y, s)) = 0 at h1
    change capVelocity tile δ (d.physical (y, s)) = 0 at h2
    simp only [h1, h2, sub_zero, norm_zero, zero_add] at e
    refine ⟨e.1, e.2.1, fun i hi => (min_le_iff.mp (e.2.2 i hi)).resolve_right ?_⟩
    change A * m y ≤ δ / 2 at hy
    linarith
  let U := sectionHoles tile d
  have mu : MeasurableSet U :=
    (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl.preimage
      d.physical.continuous.measurable
  have vol : volume U = ENNReal.ofReal P.waste :=
    (d.volume_preimage_physical _).trans (P.volume_pinwheelCompletion_uncovered hl)
  obtain ⟨R, mr, ir, nr, c, phase⟩ := residual tile hd hp hs d F anchor mg jac
    (fun y hy t ht i hi => ((small y hy t ht).2.2 i
      (by rwa [d.closedTile_sectionTile] at hi)).trans hy)
    mu (vol.trans_ne ENNReal.ofReal_ne_top) (fun _ _ _ _ => inter_subset_right)
  have np := P.waste_nonneg hl hl
  rw [measureReal_def, vol, ENNReal.toReal_ofReal np] at c
  let D := fun y => (A + 1) * m y + R y
  have dom (y) : A * m y ≤ D y := by unfold D; linarith [nm y, nr y]
  have cm : Continuous m := continuous_labelMass F cv cw sr
  refine ⟨D, ⟨(measurable_const.mul cm.measurable).add mr, (im.const_mul _).add ir,
    fun y => (mul_nonneg ha.le (nm y)).trans (dom y), fun y => ?_,
    fun y t ht => ((est y).1 t ht).trans (dom y), ?_⟩, ?_⟩
  · change m y ≤ D y
    unfold D
    linarith [mul_nonneg ha.le (nm y), nr y]
  · intro y hy t ht p
    have h : y ∈ G := (dom y).trans hy
    obtain ⟨u, v', k⟩ := small y h t ht
    refine ⟨u.trans (dom y), v'.trans (dom y), fun i hi => (k i hi).trans (dom y),
      (phase y h t ht).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (nm y)))⟩
  · unfold D
    rw [integral_add (im.const_mul _) ir, integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ A + 1), np, c]

end SquarePacking.WastedSpace.SharpWaste
