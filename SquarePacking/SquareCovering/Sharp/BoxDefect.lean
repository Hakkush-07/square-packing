module

public import SquarePacking.SquareCovering.Sharp.LineCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local excess and the multiplicity error in rotated coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))} {R : ℝ}

theorem mass_box (c : Covers t (rect L L)) (hl : 0 ≤ L) (z : Point) (R : ℝ) :
    (∫ x in box z R, excessDensity t L x) ≤ ∫ p in box z (R + 1), density t L 12 p := by
  let f := (box z R).indicator (excessDensity t L)
  have mf : Measurable f := by
    apply Measurable.indicator _ (measurableSet_box ..)
    exact (Finset.measurable_fun_sum _ fun i _ =>
      measurable_one.indicator (t i).isClosed_closedTile.measurableSet).sub
        (measurable_one.indicator (measurableSet_Icc.prod measurableSet_Icc))
  have fi : Integrable f := (c.integral_density hl).1.indicator (measurableSet_box ..)
  obtain ⟨ii, eq⟩ := integral_moving_box mf fi zero_le_one
  have iw := (density_integral c hl 12).1
  have b : (∫ p, ∫ x in box p 1, f x) ≤ ∫ p in box z (R + 1), density t L 12 p := by
    rw [← integral_indicator (measurableSet_box ..)]
    apply integral_mono ii (iw.indicator (measurableSet_box ..))
    intro p
    by_cases h : p ∈ box z (R + 1)
    · rw [indicator_of_mem h]
      have e : density t L 12 p = ∫ x in disk p 12, excessDensity t L x := by
        rw [density, localMass_eq c, ← ofReal_integral_eq_lintegral_ofReal
          (c.integral_density hl).1.integrableOn (ae_of_all _ c.density_nonneg),
          ENNReal.toReal_ofReal (integral_nonneg c.density_nonneg)]
      rw [e]
      have sub : box p 1 ⊆ disk p 12 := by
        intro x hx
        obtain ⟨a, b⟩ := mem_box_iff.mp hx
        exact disk_mono p (by norm_num : (4 : ℝ) ≤ 12) (near_disk (by linarith))
      exact (integral_mono fi.integrableOn (c.integral_density hl).1.integrableOn
        (indicator_le_self' fun x _ => c.density_nonneg x)).trans
        (setIntegral_mono_set (c.integral_density hl).1.integrableOn (ae_of_all _ c.density_nonneg)
          (Eventually.of_forall sub))
    rw [indicator_of_notMem h]
    apply le_of_eq
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply indicator_of_notMem
    intro hx'
    exact h (by rw [add_comm]; exact box_overlap hx' (mem_box_symm hx))
  rw [eq, show (∫ p, f p) = ∫ x in box z R, excessDensity t L x from
    integral_indicator (measurableSet_box ..)] at b
  have nn : 0 ≤ ∫ p in box z R, excessDensity t L p := integral_nonneg c.density_nonneg
  linarith only [b, nn]

/-- A single list of whole tiles works in both orientations of a frame. -/
theorem box_list (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (z : Point) (hr : 0 ≤ R) :
    ∃ s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))), ∀ i,
      i ∈ s ↔ (box z (2 * R) ∩ (complete t L i).closedTile).Nonempty := by
  classical
  obtain ⟨s, _, _, bound⟩ := completed_count c hl opt z (by positivity : 0 ≤ 4 * R + 1)
  refine ⟨s.filter fun i => (box z (2 * R) ∩ (complete t L i).closedTile).Nonempty, fun i =>
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨p, hp, hit⟩ := h
  apply bound i p _ hit
  let f := Complex.equivRealProdCLM.symm
  change dist (f p) (f z) < _
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  obtain ⟨a, b⟩ := mem_box_iff.mp hp
  change |p.1 - z.1| + |p.2 - z.2| < _
  linarith

theorem framed_cover (frame : UnitSquare) (d : TransportDirection)
    {a : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))}
    (mem : ∀ i, i ∈ a ↔ (box frame.center (2 * R) ∩ (complete t L i).closedTile).Nonempty)
    (p) (hp : p ∈ box 0 R) (i) (hit : p ∈ (framedTile d frame (complete t L i)).openTile) :
    i ∈ a := by
  obtain ⟨y, rfl⟩ := sectionCoord_surjective d frame p
  exact (mem i).mpr ⟨y, sectionCoord_inside d frame hp,
    (complete t L i).openTile_subset_closedTile ((sectionCoord_mem ..).mp hit)⟩

theorem defect_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) (frame : UnitSquare)
    (d : TransportDirection) {a : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))}
    (mem : ∀ i, i ∈ a ↔ (box frame.center (2 * R) ∩ (complete t L i).closedTile).Nonempty) :
    (∫ p in box 0 R, defect (framedTile d frame ∘ complete t L) a p) ≤
      ∫ p in box frame.center (2 * R + 1), density t L 12 p := by
  let q := framedTile d frame ∘ complete t L
  let U := sectionCoord d frame ⁻¹' box 0 R
  have lift := ((physical_preserves d).comp frame.measurePreserving_coord).setIntegral_preimage_emb
    ((physical_emb d).comp (frame.continuous_coord.measurable.measurableEmbedding
      frame.coord_injective)) (defect q a) (box 0 R)
  have reg : ∀ᵐ p : Point, ∀ i, p ∈ (complete t L i).closedTile → p ∈ (complete t L i).openTile :=
    ae_all_iff.mpr fun i => by
      filter_upwards [(complete t L i).closedTile_ae_eq_openTile] with p e
      exact e.mp
  have eq : (∫ p in U, defect q a (sectionCoord d frame p)) = ∫ p in U, excessDensity t L p := by
    have mu : MeasurableSet U := (measurableSet_box ..).preimage
      (d.physical.continuous.measurable.comp frame.continuous_coord.measurable)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem mu, ae_restrict_of_ae reg,
      ae_restrict_of_ae (completed_density t hl)] with p hp h e
    have hit i : sectionCoord d frame p ∈ (q i).openTile ↔ p ∈ (complete t L i).closedTile :=
      (sectionCoord_mem d frame _ p).trans ⟨fun hi =>
        (complete t L i).openTile_subset_closedTile hi, h i⟩
    rw [tsum_eq_sum (s := a) (fun i hi => indicator_of_notMem (fun hc =>
      hi (framed_cover frame d mem _ hp i ((hit i).mpr hc))) _)] at e
    unfold defect selectedDensity
    have eq' : (∑ i ∈ a, (q i).openTile.indicator (fun _ => (1 : ℝ)) (sectionCoord d frame p)) =
        1 + excessDensity t L p := by
      rw [← e]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases b : p ∈ (complete t L i).closedTile <;> simp [hit i, b]
    rw [eq', show 1 - (1 + excessDensity t L p) = -excessDensity t L p by ring,
      abs_neg, abs_of_nonneg (c.density_nonneg p)]
  apply le_trans (lift.symm.trans eq).le
  apply le_trans _ (mass_box c hl _ _)
  exact setIntegral_mono_set (c.integral_density hl).1.integrableOn (ae_of_all _ c.density_nonneg)
    (Eventually.of_forall fun _ hp => sectionCoord_inside d frame hp)

end SquarePacking.SquareCovering.Sharp
