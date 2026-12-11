module

public import SquarePacking.CubePacking.Asymptotics.ConservationLimits
public import SquarePacking.CubePacking.Asymptotics.LocalConservation
public import SquarePacking.CubePacking.Asymptotics.Exterior

/-! # Angular divergence at a window with small unused volume

The exterior grid completes windows that cross the container walls. Reflecting
a finite patch by `y ↦ x - y` reduces all translates of one smoothing kernel to
the same compactly supported test in the qualitative conservation theorem. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace SquarePacking.HypercubePacking
namespace UnitCube

/-- The reflected physical tile under the involution `y ↦ x - y`. Its axes
can retain their original signs because a cube is centrally symmetric. -/
def reflectTile (q : UnitCube 3) (x : Point 3) : UnitCube 3 := ⟨x - q.center, q.orientation⟩

private theorem coord_reflectTile (q : UnitCube 3) (x y : Point 3) :
    (q.reflectTile x).coord y = -q.coord (x - y) := by
  change q.frame (y - (x - q.center)) = -q.frame ((x - y) - q.center)
  rw [← map_neg]
  congr 1
  abel

@[simp] theorem openTile_reflectTile (q : UnitCube 3) (x : Point 3) :
    (q.reflectTile x).openTile = (fun y => x - y) ⁻¹' q.openTile := by
  ext y
  simp only [mem_preimage, mem_openTile, coord_reflectTile, Pi.neg_apply, abs_neg]

@[simp] theorem closedTile_reflectTile (q : UnitCube 3) (x : Point 3) :
    (q.reflectTile x).closedTile = (fun y => x - y) ⁻¹' q.closedTile := by
  ext y
  simp only [mem_preimage, mem_closedTile, coord_reflectTile, Pi.neg_apply, abs_neg]

@[simp] theorem faceFlux_reflectTile (q : UnitCube 3) (x : Point 3) (ψ : Junction.Space → ℝ) :
    (q.reflectTile x).faceFlux ψ = q.faceFlux ψ := rfl

end UnitCube
namespace Packing

/-- Testing the reflected cubes recovers the pointwise divergence of the smoothed
field, with the same translated kernel as in the quantitative conservation hypothesis. -/
theorem divergence_smoothedAngular_eq_testFlux {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ) (compact : HasCompactSupport φ) (x : Point 3) :
    cubicDivergence (P.smoothedAngular φ) x =
      Junction.testFlux (fun i => (P.tile i).reflectTile x) (UnitCube.angularWeight 0) φ := by
  classical
  let V (i : Fin n) := (P.tile i).faceFlux (UnitCube.angularWeight 0)
  let e (j : Fin 3) : Point 3 := Pi.single j 1
  let g (j : Fin 3) (z : Point 3) := fderiv ℝ φ z (e j)
  let b := MeasurableEquiv.subLeft x
  have hpres : MeasurePreserving b volume volume := volume.measurePreserving_sub_left x
  have hgi (j) : Integrable (fun y => g j (x - y)) :=
    (hpres.integrable_comp_emb b.measurableEmbedding).mpr
      (Junction.integrable_direction smooth compact (e j))
  have hpart (j : Fin 3) :
      (∫ y, P.angularComponent j y * g j (x-y)) =
        ∑ i, V i j * ∫ z in ((P.tile i).reflectTile x).openTile, g j z := by
    have he (y) : P.angularComponent j y * g j (x-y) =
        ∑ i, (P.tile i).openTile.indicator (fun y => V i j * g j (x-y)) y := by
      rw [angularComponent, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : y ∈ (P.tile i).openTile <;> simp [h, V]
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => ((hgi j).const_mul (V i j)).indicator
      (P.tile i).isOpen_openTile.measurableSet]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (P.tile i).isOpen_openTile.measurableSet, integral_const_mul]
    congr 1
    have hs : (P.tile i).openTile = b ⁻¹' ((P.tile i).reflectTile x).openTile := by
      ext y
      rw [UnitCube.openTile_reflectTile]
      change y ∈ (P.tile i).openTile ↔ x - (x-y) ∈ (P.tile i).openTile
      rw [sub_sub_cancel]
    rw [hs]
    exact hpres.setIntegral_preimage_emb b.measurableEmbedding (g j) _
  rw [P.divergence_smoothedAngular_eq smooth compact]
  change ∑ j, (∫ y, P.angularComponent j y * g j (x-y)) = _
  simp only [hpart, Junction.testFlux]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (Junction.tile_integral_eq_sum ((P.tile i).reflectTile x) smooth compact (V i).ofLp).symm

end Packing

/-- For every accuracy there is a positive local-waste threshold that controls
the divergence of any packing smoothed with the fixed kernel, at every point
including exterior and boundary windows. -/
theorem small_angular_divergence_of_small_local_waste {φ : Point 3 → ℝ}
    (smooth : ContDiff ℝ 1 φ) (compact : HasCompactSupport φ) {R : ℝ}
    (supp : tsupport φ ⊆ Metric.ball 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {n : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s), 0 ≤ s → ∀ x : Point 3,
      volume.real (P.uncovered ∩ {y | x - y ∈ Metric.ball 0 R}) < δ →
        |cubicDivergence (P.smoothedAngular φ) x| < ε := by
  classical
  let ψ := UnitCube.angularWeight 0
  have hψ : Continuous ψ := by
    unfold ψ UnitCube.angularWeight
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (by fun_prop)))
  obtain ⟨δ, hδ, H⟩ := Junction.uniform_testFlux_of_small_waste Metric.isOpen_ball
    (UnitCube.angularWeight_odd 0) hψ smooth compact supp hε
  refine ⟨δ, hδ, fun {n} {s} P hs x hw => ?_⟩
  let E (c : CubicExterior.Cell) := (c.tile s).reflectTile x
  have hdisE : Pairwise fun i j => Disjoint (E i).openTile (E j).openTile := by
    intro i j hij
    simpa only [E, UnitCube.openTile_reflectTile] using
      (CubicExterior.exterior_tiles_disjoint hs hij).preimage (fun y => x-y)
  let C := {c | (E c).center ∈ Metric.closedBall 0 (R+1)}
  let : Fintype C := (Junction.finite_centers E hdisE (R+1)).fintype
  let Q : Fin n ⊕ C → UnitCube 3 := Sum.elim (fun i => (P.tile i).reflectTile x) (fun c => E c.val)
  have hd : Pairwise fun i j => Disjoint (Q i).openTile (Q j).openTile := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Q, Sum.elim_inl, UnitCube.openTile_reflectTile]
        exact (P.disjoint (fun he : i = j => hij (congrArg Sum.inl he))).preimage _
      | inr j =>
        simp only [Q, E, Sum.elim_inr, Sum.elim_inl, UnitCube.openTile_reflectTile]
        exact (j.val.disjoint_interior_tile P i).preimage _
    | inr i =>
      cases j with
      | inl j =>
        simp only [Q, E, Sum.elim_inr, Sum.elim_inl, UnitCube.openTile_reflectTile]
        exact (i.val.disjoint_interior_tile P j).symm.preimage _
      | inr j =>
        exact hdisE (fun he : i.val = j.val => hij (congrArg Sum.inr (Subtype.ext he)))
  let U := P.uncovered ∩ {y | x-y ∈ Metric.ball 0 R}
  let b := MeasurableEquiv.subLeft x
  have hsub : (Metric.ball 0 R \ ⋃ i, (Q i).closedTile) ⊆ b ⁻¹' U := by
    rintro y ⟨hy, hmiss⟩
    have hnin (i : Fin n) : x-y ∉ (P.tile i).closedTile := fun hi =>
      hmiss (mem_iUnion.mpr ⟨Sum.inl i, by simpa [Q] using hi⟩)
    have hnext (c : CubicExterior.Cell) : x-y ∉ (c.tile s).closedTile := by
      intro hc
      have hh : y ∈ (E c).closedTile := by simpa [E] using hc
      have hdist := Junction.dist_center_le_one (E c) hh
      have hcC : c ∈ C := (dist_triangle (E c).center y 0).trans (by
        rw [dist_comm (E c).center y, add_comm R 1]
        exact add_le_add hdist (Metric.mem_ball.mp hy).le)
      exact hmiss (mem_iUnion.mpr ⟨Sum.inr ⟨c, hcC⟩, hh⟩)
    have hcont : x-y ∈ container 3 s := by
      by_contra he
      have hm : x-y ∉ univ.pi fun _ => Ico 0 s := fun h => he
        ⟨fun j => (mem_univ_pi.mp h j).1, fun j => (mem_univ_pi.mp h j).2.le⟩
      obtain ⟨c, hc, _⟩ := CubicExterior.existsUnique_cell hs _ hm
      exact hnext c (c.region_subset_closedTile s hc)
    exact ⟨⟨hcont, fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hnin i ((P.tile i).openTile_subset_closedTile hi)⟩, by
        change x - (x-y) ∈ Metric.ball 0 R
        rwa [sub_sub_cancel]⟩
  have hmeas : MeasurableSet U := P.measurableSet_uncovered.inter
    (Metric.isOpen_ball.measurableSet.preimage b.measurable)
  have hvol : volume (b ⁻¹' U) = volume U :=
    (volume.measurePreserving_sub_left x).measure_preimage hmeas.nullMeasurableSet
  have hf : volume U ≠ ⊤ := ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
    (measure_mono (inter_subset_left.trans (sdiff_subset (s := container 3 s))))
  have hh := H Q hd ((measure_mono hsub).trans_lt (hvol.trans_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt hf).mpr hw)))
  have he : Junction.testFlux Q ψ φ =
      Junction.testFlux (fun i => (P.tile i).reflectTile x) ψ φ := by
    simp [Junction.testFlux, Fintype.sum_sum_type, Q, E, ψ, CubicExterior.Cell.angularFlux_eq_zero]
  rw [P.divergence_smoothedAngular_eq_testFlux smooth compact]
  rwa [he] at hh

end SquarePacking.HypercubePacking
