module

public import SquarePacking.WastedSpace.SharpWaste.SlabDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase residuals on the selected half of a moving row

A wide material slab pays for every hole seen by its good starts.
Neither the source nor the residual is evaluated along a straight
vertical line.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem slab_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle →
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      ∀ {s l r t a b : ℝ} (F : TransverseFlow v s), s ∈ Icc l r → t ∈ Icc l r →
      a ≤ b → l + 2 ≤ r → (∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b) →
      ∀ {G : Set ℝ}, MeasurableSet G → G ⊆ Icc a b →
      (∀ y ∈ G, ∀ u ∈ Icc l r, 1 / 2 ≤ F.jacobian u y) →
      (∀ y ∈ G, ∀ u ∈ Icc l r, ∀ i, F.sectionPath y u ∈ (tile i).closedTile →
        (tile i).inclination ≤ δ / 2) →
      let W := Restart.swept F (windowDensity tile) a b l r
      let q := sourceIntegral F t (windowSource tile δ .vertical)
      ∃ R : ℝ → ℝ, Integrable R ∧ (∀ y, 0 ≤ R y) ∧ (∫ y, R y) ≤ C * W ∧
        ∀ y ∈ G, pathResidual (rowCharacter tile s) (rowCharacter tile t)
          (F.position t) q y ≤ R y := by
  obtain ⟨C, hc, res⟩ := path_residual
  refine ⟨C, hc, ?_⟩
  intro ι tile hd δ hp hs v s l r t a b F anchor ht ab time wide G mg sub jac small W q
  let d := TransportDirection.vertical
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have speed (p) : ‖v p‖ ≤ 1 := by
    change ‖-capVelocity tile δ p‖ ≤ 1
    rw [norm_neg, Real.norm_eq_abs]
    exact ((field_regular hd hp hs').2.2 p).2.trans (by linarith [Real.pi_le_four])
  let : Countable ι := countable_tiles tile hd
  have mh : MeasurableSet (sectionHoles tile d) :=
    (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl.preimage
      d.physical.continuous.measurable
  obtain ⟨U, mu, cost, cover⟩ := buffered_holes F speed ab time wide mh
  rw [section_density] at cost
  change volume U ≤ ENNReal.ofReal W at cost
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  obtain ⟨R, _, ii, nn, mass, bound⟩ := res tile hd hp hs d F anchor mg jac
    (fun y hy u hu i hi => small y hy u hu i (by rwa [d.closedTile_sectionTile] at hi))
    mu fin (fun y hy u hu => (inter_subset_inter
      (disk_mono _ (by norm_num : (10 : ℝ) ≤ 60)) Subset.rfl).trans
      (cover _ ⟨hu, (F.strictMono_position u).monotone.mapsTo_Icc (sub hy)⟩))
  have nw : 0 ≤ W := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) _ _ (anchor.1.trans anchor.2)
  have cmp := ENNReal.toReal_mono ENNReal.ofReal_ne_top cost
  rw [ENNReal.toReal_ofReal nw] at cmp
  exact ⟨R, ii, nn, mass.trans (mul_le_mul_of_nonneg_left cmp hc), fun y hy => bound y hy t ht⟩

theorem transport_error {e T H A C W : ℝ} (pe : 0 < e) (nt : 0 ≤ T) (nh : 0 ≤ H)
    (na : 0 ≤ A) (nw : 0 ≤ W) {G : Set ℝ} {x : ℝ} (sub : G ⊆ rowSpan x (1 / e))
    {R : ℝ → ℝ} (ii : Integrable R) (nn : ∀ y, 0 ≤ R y) (cost : (∫ y, R y) ≤ C * W) :
    let D := 2 * Real.pi * (A * (H * e) * W + 2 * T * e * (A * W))
    IntegrableOn (fun y => R y + D) G ∧
    (∫ y in G, R y + D) ≤ (C + 4 * Real.pi * A * (H + 2 * T)) * W := by
  intro D
  have ic : IntegrableOn (fun _ => D) G := integrableOn_const
    ((measure_mono sub).trans_lt measure_Icc_lt_top).ne
  refine ⟨ii.integrableOn.add ic, ?_⟩
  have size := (measureReal_mono (μ := volume) sub measure_Icc_lt_top.ne).trans_eq
    (length_side _ (by positivity))
  rw [integral_add ii.integrableOn ic, setIntegral_const, smul_eq_mul]
  apply (add_le_add ((setIntegral_le_integral ii (ae_of_all _ nn)).trans cost)
    (mul_le_mul_of_nonneg_right size (by unfold D; positivity : 0 ≤ D))).trans_eq
  unfold D
  field_simp
  ring

end SquarePacking.WastedSpace.SharpWaste
