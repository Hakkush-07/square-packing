module

public import SquarePacking.WastedSpace.SharpWaste.VectorCap
public import SquarePacking.WastedSpace.SharpWaste.SpeedError
public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The smoothed two-component tilt

The radius-ten waste controls the smoothing error on every closed tile.
The estimate is independent of the clipping threshold.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

def smoothComponent {ι : Type*} (tile : ι → UnitSquare) (g : UnitSquare → ℝ) : Point → ℝ :=
  convolution (tileField tile (g ∘ tile)) angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume

/-- The first component is exactly the field used in the line energy estimate. -/
def capField {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) (p : Point) : ℂ :=
  ⟨signedField tile δ p, smoothComponent tile (crossCap δ) p⟩

/-- The reference tile may meet the smoothing neighborhood without
containing its center. This also gives control in the uncovered area. -/
theorem exists_near_component_error {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ g : UnitSquare → ℝ,
      (∀ q, |g q| ≤ K * δ) → (∀ q r, |g q - g r| ≤ K * orientationDist q.angle r.angle) →
      ∀ i p, (disk p 4 ∩ (tile i).closedTile).Nonempty →
      |smoothComponent tile g p - g (tile i)| ≤ C * wasteAt tile p := by
  obtain ⟨A, hA, geom⟩ := exists_orientationDist_le_localWaste.{0}
  obtain ⟨M, m⟩ := compact_angleKernel.exists_bound_of_continuous contDiff_angleKernel.continuous
  have hM := (norm_nonneg _).trans (m 0)
  refine ⟨K * A + M * (K * (Real.pi / 8)), by positivity, ?_⟩
  intro ι tile hd δ hp hs g hbound lip i p meet
  let κ (x : Point) := angleKernel (p - x)
  let f := g ∘ tile
  let w := (localWaste (⋃ k, (tile k).closedTile)ᶜ 10 p).toReal
  let v := g (tile i)
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hκ : Integrable κ := integrable_angleKernel_sub p
  have hb (j) : |f j| ≤ K * δ := hbound (tile j)
  have near (j) (hj : (disk p 4 ∩ (tile j).closedTile).Nonempty) :
      |f j - v| ≤ K * (A * w) := (lip (tile j) (tile i)).trans
    (mul_le_mul_of_nonneg_left (geom ι tile hd p j i hj meet) hK.le)
  have err := tileField_test_error_le tile hd f (mul_pos hK hp).le hb p hκ
    ((angleKernel_support p).trans (disk_mono p (by norm_num))) hM
    (fun x => by simpa [κ, Real.norm_eq_abs] using m (p - x)) (by positivity) near
  have int : Integrable (fun x => κ x * tileField tile f x) :=
    hκ.mul_bdd (measurable_tileField tile hd f).aestronglyMeasurable
      (Filter.Eventually.of_forall (abs_tileField_le tile hd f (mul_pos hK hp).le hb))
  have fixed : ∫ x, κ x = 1 := integral_angleKernel_sub p
  have mass : ∫ x, |κ x| = 1 := by
    simpa only [κ, abs_of_nonneg (angleKernel_nonneg _)] using integral_angleKernel_sub p
  have eq : smoothComponent tile g p = ∫ x, κ x * tileField tile f x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  simp_rw [mul_sub] at err
  rw [integral_sub int (hκ.mul_const v), integral_mul_const, fixed, one_mul,
    mass, one_mul, ← eq] at err
  have cap : |v| ≤ K * (Real.pi / 8) := (hbound _).trans (by gcongr)
  apply err.trans
  change K * (A * w) + M * |v| * w ≤ _ * w
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap hM) hw]

/-- Vector estimate on all tilts, including the saturated arc. -/
theorem exists_near_capField_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ i p,
      (disk p 4 ∩ (tile i).closedTile).Nonempty →
      ‖capField tile δ p - capVector δ (tile i)‖ ≤ C * wasteAt tile p := by
  obtain ⟨C, hc, est⟩ := exists_near_component_error (by norm_num : (0 : ℝ) < 9)
  refine ⟨C + C, by positivity, ?_⟩
  intro ι tile hd δ hp hs i p hi
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans
      ((norm_capVector hp hs q).trans_le (min_le_right ..))
  have le : δ ≤ 9 * δ := by linarith
  rw [add_mul]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact add_le_add
    (est tile hd hp hs (signedCap δ) (fun q => (abs_signedCap_le hp.le q).trans le)
      (fun q r => (cap_components_le hp hs q r).1) i p hi)
    (est tile hd hp hs (crossCap δ) (fun q => (cross q).trans le)
      (fun q r => (cap_components_le hp hs q r).2) i p hi)

theorem exists_component_error {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ g : UnitSquare → ℝ,
      (∀ q, |g q| ≤ K * δ) → (∀ q r, |g q - g r| ≤ K * orientationDist q.angle r.angle) →
      ∀ i p, p ∈ (tile i).closedTile →
      |smoothComponent tile g p - g (tile i)| ≤ C * wasteAt tile p := by
  obtain ⟨C,hC,near⟩ := exists_near_component_error hK
  exact ⟨C,hC,fun {_} tile hd {_} hp hs g bound lip i p h => near tile hd hp hs g bound lip i p
    ⟨p,Metric.mem_ball_self (by norm_num),h⟩⟩

theorem exists_capField_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ i p, p ∈ (tile i).closedTile →
      ‖capField tile δ p - capVector δ (tile i)‖ ≤ C * wasteAt tile p := by
  obtain ⟨C,hC,near⟩ := exists_near_capField_error
  exact ⟨C,hC,fun {_} tile hd {_} hp hs i p h => near tile hd hp hs i p
    ⟨p,Metric.mem_ball_self (by norm_num),h⟩⟩

end SquarePacking.WastedSpace.SharpWaste
