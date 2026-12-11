module

public import SquarePacking.CubePacking.Asymptotics.CubeJunction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Face-normal conservation on a tiled neighborhood

The union of the tiles with a given intrinsic axis is invariant along that axis
near every point of an exact tiling. Testing this statement against a derivative
and summing over the finitely many unoriented axes gives conservation of every
odd face-normal flux. -/

@[expose] public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology RealInnerProductSpace

namespace SquarePacking.HypercubePacking
namespace Junction

theorem integrable_direction {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ)
    (compact : HasCompactSupport χ) (v : Point 3) : Integrable (fun x => fderiv ℝ χ x v) :=
  Continuous.integrable_of_hasCompactSupport
    ((smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const) (compact.fderiv_apply ℝ v)

/-- Translation invariance along one direction near the support makes its tested
derivative integrate to zero, including for sets with boundary. -/
theorem integral_direction_eq_zero_of_invariant {S : Set (Point 3)} (hm : MeasurableSet S)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ) (v : Point 3)
    (line : ∀ x ∈ tsupport χ, ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S ↔ x ∈ S) :
    (∫ x in S, fderiv ℝ χ x v) = 0 := by
  classical
  let g := S.indicator χ
  let g' := S.indicator (fun x => fderiv ℝ χ x v)
  have hi : Integrable g := (smooth.continuous.integrable_of_hasCompactSupport compact).indicator hm
  have hi' : Integrable g' := (integrable_direction smooth compact _).indicator hm
  have hzero (x : Point 3) : HasLineDerivAt ℝ (fun _ : Point 3 => (0 : ℝ)) 0 x v :=
    hasDerivAt_const _ _
  have hder (x : Point 3) : HasLineDerivAt ℝ g (g' x) x v := by
    by_cases hx : x ∈ tsupport χ
    · have hline := line x hx
      by_cases hs : x ∈ S
      · have d := ((smooth.differentiable one_ne_zero).differentiableAt (x := x)).hasFDerivAt
        rw [show g' x = fderiv ℝ χ x v from indicator_of_mem hs _]
        apply HasDerivAt.congr_of_eventuallyEq (d.hasLineDerivAt v)
        filter_upwards [hline] with t ht
        exact indicator_of_mem (ht.mpr hs) _
      · rw [show g' x = 0 from indicator_of_notMem hs _]
        apply HasDerivAt.congr_of_eventuallyEq (hzero x)
        filter_upwards [hline] with t ht
        exact indicator_of_notMem (fun h => hs (ht.mp h)) _
    · have he : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        by_cases hs : y ∈ S <;> simp [g, hs, hy]
      have hz : g' x = 0 := by
        by_cases hs : x ∈ S <;> simp [g', hs, fderiv_of_notMem_tsupport ℝ hx]
      rw [hz]
      exact (hzero x).congr_of_eventuallyEq he
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun _ : Point 3 => (1 : ℝ))
    (f' := fun _ => 0) (g := g) (g' := g') (v := v) (by simp)
    (by simpa using hi') (by simpa using hi) (fun _ _ => hasDerivAt_const _ _) (fun x _ => hder x)
  rw [← integral_indicator hm]
  simpa [g'] using h

/-- Each unoriented axis separately gives a vanishing integral on a locally tiled
region containing the support of the test. -/
theorem integral_axis_derivative_eq_zero {ι : Type*} [Finite ι] (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ)
    (covered : ∀ x ∈ tsupport χ, (⋃ i, (q i).closedTile) ∈ 𝓝 x) (v : Space) :
    (∫ x in tilesWithAxis q v, fderiv ℝ χ x v.ofLp) = 0 :=
  integral_direction_eq_zero_of_invariant (isClosed_tilesWithAxis q v).measurableSet smooth compact
    v.ofLp (fun x hx => eventually_mem_tilesWithAxis_iff q hd (covered x hx) v)

/-- The pairing of the physical tile flux with the gradient of a test. -/
def testFlux {ι : Type*} [Fintype ι] (q : ι → UnitCube 3) (ψ : Space → ℝ) (χ : Point 3 → ℝ) : ℝ :=
  ∑ i, ∫ x in (q i).openTile, fderiv ℝ χ x ((q i).faceFlux ψ).ofLp

/-- Tile boundaries are negligible for the set integrals defining the weak flux. -/
theorem closedTile_ae_eq_openTile (q : UnitCube 3) : q.closedTile =ᵐ[volume] q.openTile := by
  have hz : volume (q.closedTile \ q.openTile) = 0 := by
    rw [measure_sdiff q.openTile_subset_closedTile q.isOpen_openTile.measurableSet.nullMeasurableSet
      (by simp)]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
  exact ⟨fun h => by_contra fun hn => hx ⟨h, hn⟩, fun h => q.openTile_subset_closedTile h⟩

private theorem sum_axis_derivative {ι : Type*} [Fintype ι] (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ)
    (covered : ∀ x ∈ tsupport χ, (⋃ i, (q i).closedTile) ∈ 𝓝 x) (v : Space)
    [DecidablePred (fun i => v ∈ (q i).orientationAxes)] :
    ∑ i, (if v ∈ (q i).orientationAxes then ∫ x in (q i).openTile, fderiv ℝ χ x v.ofLp
      else 0) = 0 := by
  classical
  let I := Finset.univ.filter fun i => v ∈ (q i).orientationAxes
  have he : tilesWithAxis q v =ᵐ[volume] ⋃ i ∈ I, (q i).openTile := by
    filter_upwards [eventually_all.mpr (fun i => closedTile_ae_eq_openTile (q i))] with x hx
    simp only [tilesWithAxis, mem_iUnion, Subtype.exists, exists_prop]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hx]
  rw [← Finset.sum_filter, ← integral_biUnion_finset I
    (fun i _ => (q i).isOpen_openTile.measurableSet) (fun _ _ _ _ hij => hd hij)
    (fun _ _ => (integrable_direction smooth compact _).integrableOn),
    ← setIntegral_congr_set he]
  exact integral_axis_derivative_eq_zero q hd smooth compact covered v

private def pick (s : Set Space) : Space := by
  classical
  exact if h : s.Nonempty then h.choose else 0
private def representative (v : Space) : Space := pick {v, -v}

private theorem representative_parallel (v : Space) : Parallel (representative v) v := by
  have h : ({v, -v} : Set Space).Nonempty := ⟨v, by simp⟩
  simpa [representative, pick, h, Parallel] using h.choose_spec

private theorem representative_eq {u v : Space} : representative u = representative v ↔
    Parallel u v := by
  constructor
  · intro he
    exact (representative_parallel u).symm.trans (he ▸ representative_parallel v)
  · rintro (rfl | rfl)
    · rfl
    · simp only [representative, neg_neg, Set.pair_comm (-v) v]

private theorem representative_injective (q : UnitCube 3) :
    Injective (fun j => representative (q.faceNormal j)) := by
  intro i j he
  by_contra h
  have hz : ⟪q.faceNormal i, q.faceNormal j⟫ = 0 := by
    simp [UnitCube.faceNormal, EuclideanSpace.inner_single_right, Ne.symm h]
  have hn : ⟪q.faceNormal j, q.faceNormal j⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (by simp [UnitCube.faceNormal])
  rcases representative_eq.mp he with e | e <;> rw [e] at hz <;> simp_all

private theorem weighted_representative (ψ : Space → ℝ) (odd : Function.Odd ψ) (v : Space) :
    ψ (representative v) • (representative v).ofLp = ψ v • v.ofLp := by
  rcases representative_parallel v with h | h
  · rw [h]
  · rw [h, odd v, WithLp.ofLp_neg, neg_smul, smul_neg, neg_neg]

private theorem faceFlux_eq_sum (q : UnitCube 3) (ψ : Space → ℝ) :
    (q.faceFlux ψ).ofLp = ∑ j, ψ (q.faceNormal j) • (q.faceNormal j).ofLp := by
  ext i
  change q.faceFlux ψ i = _
  simp only [UnitCube.faceFlux_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← q.faceNormal_apply]
  exact mul_comm _ _

/-- On an exactly tiled neighborhood every odd face-normal flux has zero
distributional divergence. The orientations and the incidences are arbitrary. -/
theorem testFlux_eq_zero_of_covered {ι : Type*} [Fintype ι] (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    {ψ : Space → ℝ} (odd : Function.Odd ψ) {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ)
    (compact : HasCompactSupport χ) (covered : ∀ x ∈ tsupport χ, (⋃ i, (q i).closedTile) ∈ 𝓝 x) :
    testFlux q ψ χ = 0 := by
  classical
  let A (i : ι) := Finset.univ.image fun j => representative ((q i).faceNormal j)
  let K := Finset.univ.biUnion A
  let g (i : ι) (v : Space) := ψ v * ∫ x in (q i).openTile, fderiv ℝ χ x v.ofLp
  have hK {v : Space} (hv : v ∈ K) : representative v = v := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact representative_eq.mpr (representative_parallel _)
  have hcard (i : ι) : K.filter (fun v => v ∈ (q i).orientationAxes) = A i := by
    ext v
    constructor
    · rintro hv
      obtain ⟨hvK, j, hj⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (representative_eq.mpr hj.symm).trans
        (hK hvK)⟩
    · intro hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨j, representative_parallel _⟩
  have hone (i : ι) : (∫ x in (q i).openTile, fderiv ℝ χ x ((q i).faceFlux ψ).ofLp) =
      ∑ v ∈ K, if v ∈ (q i).orientationAxes then g i v else 0 := by
    rw [← Finset.sum_filter, hcard, Finset.sum_image (representative_injective (q i)).injOn]
    simp only [faceFlux_eq_sum, map_sum, map_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun j _ => ((integrable_direction smooth compact _).const_mul
      (ψ ((q i).faceNormal j))).integrableOn]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [g]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (q i).isOpen_openTile.measurableSet
    intro x _
    simpa only [map_smul, smul_eq_mul] using
      congrArg (fderiv ℝ χ x) (weighted_representative ψ odd ((q i).faceNormal j)).symm
  simp only [testFlux, hone, Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := K)]
  apply Finset.sum_eq_zero
  intro v _
  have h := congrArg (ψ v * ·) (sum_axis_derivative q hd smooth compact covered v)
  simpa only [Finset.mul_sum, mul_ite, mul_zero, g] using h

/-- Zero uncovered volume on an open set suffices. Any gap in a finite union of
closed cubes would contain an open ball. -/
theorem testFlux_eq_zero_of_zero_waste {ι : Type*} [Fintype ι] (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    {D : Set (Point 3)} (hD : IsOpen D) (hw : volume (D \ ⋃ i, (q i).closedTile) = 0)
    {ψ : Space → ℝ} (odd : Function.Odd ψ) {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ)
    (compact : HasCompactSupport χ) (supp : tsupport χ ⊆ D) : testFlux q ψ χ = 0 := by
  have hg := hD.sdiff (isClosed_iUnion_of_finite fun i => (q i).isClosed_closedTile)
  have he := (hg.measure_eq_zero_iff (μ := volume)).mp hw
  apply testFlux_eq_zero_of_covered q hd odd smooth compact
  intro x hx
  apply mem_of_superset (hD.mem_nhds (supp hx))
  exact sdiff_eq_empty.mp he

end Junction
end SquarePacking.HypercubePacking
