module

public import SquarePacking.CubePacking.Asymptotics.ExactConservation
public import SquarePacking.HypercubePacking.PackingLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limits of the face-normal flux in packings with vanishing local waste -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace SquarePacking.HypercubePacking

namespace UnitCube

theorem tendsto_faceNormal {α : Type*} {l : Filter α} {q : α → UnitCube 3} {Q : UnitCube 3}
    (ht : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters)) (j : Fin 3) :
    Tendsto (fun n => (q n).faceNormal j) l (𝓝 (Q.faceNormal j)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun n => (q n).faceNormal j i) l (𝓝 (Q.faceNormal j i))
  simp only [faceNormal_apply]
  exact tendsto_pi_nhds.mp (tendsto_frame ht (tendsto_const_nhds (x := Pi.single i 1))) j

private theorem tendsto_faceFlux_apply {q : ℕ → UnitCube 3} {Q : UnitCube 3}
    (ht : Tendsto (fun n => (q n).parameters) atTop (𝓝 Q.parameters))
    {ψ : Junction.Space → ℝ} (hψ : Continuous ψ) (i : Fin 3) :
    Tendsto (fun n => (q n).faceFlux ψ i) atTop (𝓝 (Q.faceFlux ψ i)) := by
  simp only [faceFlux_apply]
  exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp
    (tendsto_frame ht (tendsto_const_nhds (x := Pi.single i 1))) j).mul
    (hψ.continuousAt.tendsto.comp (tendsto_faceNormal ht j))

/-- Moving the center and orthogonal frame continuously moves the integral of any
fixed integrable function over the tile. The limiting boundary has measure zero. -/
theorem tendsto_openTile_integral {q : ℕ → UnitCube 3} {Q : UnitCube 3}
    (ht : Tendsto (fun n => (q n).parameters) atTop (𝓝 Q.parameters))
    {f : Point 3 → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ x in (q n).openTile, f x) atTop (𝓝 (∫ x in Q.openTile, f x)) := by
  let F (n : ℕ) := (q n).openTile.indicator f
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (Q.openTile.indicator f x)) := by
    filter_upwards [Junction.closedTile_ae_eq_openTile Q] with x hx
    by_cases ho : x ∈ Q.openTile
    · rw [indicator_of_mem ho]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_inside_openTile ht ho] with n hn
      exact (indicator_of_mem hn f).symm
    · rw [indicator_of_notMem ho]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_outside_closedTile ht (tendsto_const_nhds (x := x))
        (mt hx.mp ho)] with n hn
      exact (indicator_of_notMem (fun ho' => hn ((q n).openTile_subset_closedTile ho')) f).symm
  have h := tendsto_integral_of_dominated_convergence (F := F) (fun x => ‖f x‖)
    (fun n => (hf.indicator (q n).isOpen_openTile.measurableSet).aestronglyMeasurable) hf.norm
    (fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ (q n).openTile <;> simp [F, hx]) hlim
  simpa only [F, integral_indicator (q _).isOpen_openTile.measurableSet,
    integral_indicator Q.isOpen_openTile.measurableSet] using h

end UnitCube
namespace Junction

theorem tile_integral_eq_sum (q : UnitCube 3) {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ)
    (compact : HasCompactSupport χ) (v : Point 3) :
    (∫ x in q.openTile, fderiv ℝ χ x v) =
      ∑ j, v j * ∫ x in q.openTile, fderiv ℝ χ x (Pi.single j 1) := by
  have he : ∑ j, v j • (Pi.single j 1 : Point 3) = v := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => arg 2; intro x; rw [← he, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [integral_finsetSum _ fun j _ => ((integrable_direction smooth compact _).const_mul
    (v j)).integrableOn]
  simp only [integral_const_mul]

/-- The weak flux of a finite family is continuous in its cube parameters. -/
theorem tendsto_testFlux {ι : Type*} [Fintype ι] {q : ℕ → ι → UnitCube 3} {Q : ι → UnitCube 3}
    (ht : ∀ i, Tendsto (fun n => (q n i).parameters) atTop (𝓝 (Q i).parameters))
    {ψ : Space → ℝ} (hψ : Continuous ψ) {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ)
    (compact : HasCompactSupport χ) :
    Tendsto (fun n => testFlux (q n) ψ χ) atTop (𝓝 (testFlux Q ψ χ)) := by
  unfold testFlux
  apply tendsto_finsetSum
  intro i _
  have he (u : UnitCube 3) := tile_integral_eq_sum u smooth compact (u.faceFlux ψ).ofLp
  simp only [he]
  exact tendsto_finsetSum _ fun j _ =>
    (UnitCube.tendsto_faceFlux_apply (ht i) hψ j).mul
      (UnitCube.tendsto_openTile_integral (ht i) (integrable_direction smooth compact _))

/-- In a bounded family with a fixed number of labels, positive local waste
tending to zero forces the flux against a fixed test to tend uniformly to zero. -/
theorem uniform_testFlux_of_bounded_centers (n : ℕ) (R : ℝ) {D : Set (Point 3)} (hD : IsOpen D)
    {ψ : Space → ℝ} (odd : Function.Odd ψ) (hψ : Continuous ψ)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ)
    (supp : tsupport χ ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ q : Fin n → UnitCube 3, (∀ i, (q i).center ∈ Metric.closedBall 0 R) →
      (Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) →
      volume (D \ ⋃ i, (q i).closedTile) < ENNReal.ofReal δ → |testFlux q ψ χ| < ε := by
  classical
  by_contra! h
  let t (m : ℕ) := (1 : ℝ) / ((m : ℝ) + 1)
  have hpos (m) : 0 < t m := by dsimp [t]; positivity
  choose q hb hd hw hbad using fun m => h (t m) (hpos m)
  obtain ⟨Q, φ, hφ, ht⟩ := exists_subseq_cube_parameters q R hb
  have h₀ : Tendsto (fun m : ℕ => ENNReal.ofReal (t (φ m))) atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    simpa [t, Function.comp_def] using H
  have hw' : Tendsto (fun m => volume (D \ ⋃ i, (q (φ m) i).closedTile)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => zero_le)
      (fun m => (hw (φ m)).le)
  have cov := covered_of_tendsto_waste_zero hD ht hw'
  have he := testFlux_eq_zero_of_covered Q (disjoint_openTile_of_tendsto ht fun m => hd (φ m))
    odd smooth compact (fun x hx => mem_of_superset (hD.mem_nhds (supp hx)) cov)
  have hh := (tendsto_testFlux ht hψ smooth compact).abs
  rw [he, abs_zero] at hh
  exact hε.not_ge (ge_of_tendsto hh (Eventually.of_forall fun m => hbad (φ m)))

theorem dist_center_le_one (q : UnitCube 3) {p : Point 3} (hp : p ∈ q.closedTile) :
    dist p q.center ≤ 1 := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h := (PiLp.norm_apply_le (WithLp.toLp 2 (p - q.center)) j).trans
    (UnitCube.norm_sub_center_le hp)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  change ‖p j - q.center j‖ ≤ 1
  exact h.trans (by change Real.sqrt 3 / 2 ≤ 1; nlinarith only [hs])

private def countBound (R : ℝ) : ℕ := ⌊(volume (Metric.closedBall (0 : Point 3) (R + 1))).toReal⌋₊

private theorem count_centers_le {ι : Type*} (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) (R : ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, (q i).center ∈ Metric.closedBall 0 R) : s.card ≤ countBound R := by
  have hsub : (⋃ i ∈ s, (q i).openTile) ⊆ Metric.closedBall 0 (R + 1) := by
    apply iUnion₂_subset
    intro i hi p hp
    exact (dist_triangle p (q i).center 0).trans (by
      linarith [dist_center_le_one (q i) ((q i).openTile_subset_closedTile hp),
        Metric.mem_closedBall.mp (hs i hi)])
  have h := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset (fun i _ j _ hij => hd hij)
    (fun i _ => (q i).isOpen_openTile.measurableSet)] at h
  simp only [UnitCube.volume_openTile, Finset.sum_const, nsmul_one] at h
  apply Nat.le_floor
  simpa using ENNReal.toReal_mono (isCompact_closedBall ..).measure_ne_top h

/-- Only finitely many unit cubes of a packing can have their centers in a given ball. -/
theorem finite_centers {ι : Type*} (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) (R : ℝ) :
    {i | (q i).center ∈ Metric.closedBall 0 R}.Finite := by
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (countBound R + 1)
  have hle := count_centers_le q hd R s fun i hi => hs hi
  omega

/-- The junction classification also holds for an arbitrarily indexed packing.
Disjoint unit cubes are automatically locally finite. -/
theorem classify_packing_junction {ι : Type*} (q : ι → UnitCube 3) (p : Point 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (hc : (⋃ i, (q i).closedTile) ∈ 𝓝 p) {a : ι} (ha : p ∈ (q a).closedTile) :
    (∀ c, p ∈ (q c).closedTile → (q c).orientationAxes = (q a).orientationAxes) ∨
    ∃ b v, p ∈ (q b).closedTile ∧ (q a).orientationAxes ≠ (q b).orientationAxes ∧
      v ∈ (q a).orientationAxes ∧ v ∈ (q b).orientationAxes ∧
      (∀ c, p ∈ (q c).closedTile →
        (q c).orientationAxes = (q a).orientationAxes ∨
          (q c).orientationAxes = (q b).orientationAxes) ∧
      tileRegion q p (q a).orientationAxes = {x | 0 ≤ inner ℝ v x} ∧
      tileRegion q p (q b).orientationAxes = {x | inner ℝ v x ≤ 0} := by
  classical
  let s := {i | (q i).center ∈ Metric.closedBall 0 (dist p 0 + 2)}
  let : Fintype s := (finite_centers q hd _).fintype
  let Q (i : s) := q i.val
  have near {i : ι} {y : Point 3} (hy : y ∈ Metric.ball p 1) (hi : y ∈ (q i).closedTile) :
      i ∈ s := by
    have h₁ := dist_triangle (q i).center y 0
    have h₂ := dist_triangle y p 0
    have h₃ := dist_center_le_one (q i) hi
    rw [dist_comm y (q i).center] at h₃
    exact Metric.mem_closedBall.mpr (by linarith only [h₁, h₂, h₃, Metric.mem_ball.mp hy])
  have incident {i : ι} (hi : p ∈ (q i).closedTile) : i ∈ s :=
    near (Metric.mem_ball_self zero_lt_one) hi
  have hcov : (⋃ i, (Q i).closedTile) ∈ 𝓝 p := by
    filter_upwards [hc, Metric.ball_mem_nhds p zero_lt_one] with y hy hclose
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨i, near hclose hi⟩, hi⟩
  have he (A : Set Space) : tileRegion Q p A = tileRegion q p A := by
    ext v
    constructor <;> intro h
    · obtain ⟨⟨i, hi⟩, hv⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨i.val, hi⟩, hv⟩
    · obtain ⟨⟨i, hi⟩, hv⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨⟨i, incident (incident_of_tangent hv)⟩, hi⟩, hv⟩
  rcases classify_cube_junction Q p (fun _ _ h => hd (Subtype.val_injective.ne h)) hcov
      (a := ⟨a, incident ha⟩) ha with hall | ⟨b, v, hb, hne, hva, hvb, htwo, hpos, hneg⟩
  · exact Or.inl fun c h => hall ⟨c, incident h⟩ h
  · exact Or.inr ⟨b.val, v, hb, hne, hva, hvb, fun c h => htwo ⟨c, incident h⟩ h,
      (he _).symm.trans hpos, (he _).symm.trans hneg⟩

/-- For a fixed odd continuous weight and a fixed compactly supported test, small
uncovered volume forces small weak flux, uniformly in the number and placement of
the unit cubes. The domain can be any open neighborhood of the support. -/
theorem uniform_testFlux_of_small_waste {D : Set (Point 3)} (hD : IsOpen D)
    {ψ : Space → ℝ} (odd : Function.Odd ψ) (hψ : Continuous ψ)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ)
    (supp : tsupport χ ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] (q : ι → UnitCube 3),
      (Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) →
      volume (D \ ⋃ i, (q i).closedTile) < ENNReal.ofReal δ → |testFlux q ψ χ| < ε := by
  classical
  obtain ⟨R, hR⟩ := compact.isBounded.subset_ball (0 : Point 3)
  let V := D ∩ Metric.ball 0 R
  have hV : IsOpen V := hD.inter Metric.isOpen_ball
  have hsupp : tsupport χ ⊆ V := subset_inter supp hR
  let M := countBound (R + 1)
  choose δ hδ H using fun l : Fin (M + 1) =>
    uniform_testFlux_of_bounded_centers l.val (R + 1) hV odd hψ smooth compact hsupp hε
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ m, hδ m, fun {ι} _ q hd hw => ?_⟩
  let s := Finset.univ.filter fun i => (q i).center ∈ Metric.closedBall 0 (R + 1)
  have hs (i : ι) : i ∈ s ↔ (q i).center ∈ Metric.closedBall 0 (R + 1) := by simp [s]
  have hlocal {i : ι} {x : Point 3} (hx : x ∈ V) (hi : x ∈ (q i).closedTile) : i ∈ s := by
    apply (hs i).mpr
    apply (dist_triangle (q i).center x 0).trans
    rw [dist_comm (q i).center x, add_comm R 1]
    exact add_le_add (dist_center_le_one (q i) hi) (Metric.mem_ball.mp hx.2).le
  let e := s.equivFin.symm
  let Q (j : Fin s.card) := q (e j).val
  let l : Fin (M + 1) := ⟨s.card, Nat.lt_succ_of_le (count_centers_le q hd _ s
    (fun i hi => (hs i).mp hi))⟩
  have hdis : Pairwise fun i j => Disjoint (Q i).openTile (Q j).openTile :=
    fun _ _ h => hd ((Subtype.val_injective.comp e.injective).ne h)
  have hsub : (V \ ⋃ j, (Q j).closedTile) ⊆ D \ ⋃ i, (q i).closedTile := by
    rintro x ⟨hx, hh⟩
    refine ⟨hx.1, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    let a : s := ⟨i, hlocal hx hi⟩
    exact hh (mem_iUnion.mpr ⟨e.symm a, by simpa [Q, a] using hi⟩)
  have hsmall := H l Q (fun j => (hs _).mp (e j).property) hdis
    ((measure_mono hsub).trans_lt (hw.trans_le
      (ENNReal.ofReal_le_ofReal (hm l (Finset.mem_univ _)))))
  have he : testFlux Q ψ χ = testFlux q ψ χ := by
    let f (i : ι) := ∫ x in (q i).openTile, fderiv ℝ χ x ((q i).faceFlux ψ).ofLp
    change ∑ j, f (e j).val = ∑ i, f i
    rw [e.sum_comp (fun j : s => f j.val), Finset.sum_coe_sort s]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hmiss : x ∉ tsupport χ := fun h => hi (hlocal (hsupp h)
      ((q i).openTile_subset_closedTile hx))
    simp [fderiv_of_notMem_tsupport ℝ hmiss]
  rwa [he] at hsmall

end Junction
end SquarePacking.HypercubePacking
