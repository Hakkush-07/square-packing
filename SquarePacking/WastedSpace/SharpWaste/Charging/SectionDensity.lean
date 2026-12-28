module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Propagation
public import SquarePacking.WastedSpace.SharpWaste.WindowTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A section density controlling nearby tiles and holes

The radius-thirty term dominates every radius-ten disk along
a segment of length five. This lets a section pay for boxes
on either side, including boxes whose centers lie in holes.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*}

def buffer (tile : ι → UnitSquare) (q : Point) :=
  (localWaste (⋃ i, (tile i).closedTile)ᶜ 30 q).toReal

def density (tile : ι → UnitSquare) (δ C : ℝ) (q : Point) :=
  ‖capField tile δ q‖ + C * buffer tile q

theorem buffer_nonneg (tile : ι → UnitSquare) (q : Point) : 0 ≤ buffer tile q :=
  ENNReal.toReal_nonneg

theorem buffer_continuous (tile : ι → UnitSquare) : Continuous (buffer tile) :=
  continuous_hole_charge _ 30

theorem shift_disk {p q : Point} (near : dist p q ≤ 5) : disk p 10 ⊆ disk q 30 ∧
    disk p 30 ⊆ disk q 200 ∧ p ∈ disk q 30 := by
  let e := Complex.equivRealProdCLM.symm
  have lim : dist (e p) (e q) ≤ 10 := by
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |p.1 - q.1| + |p.2 - q.2| ≤ 10
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at near
    linarith [near.1, near.2]
  refine ⟨?_, ?_, lim.trans_lt (by norm_num : (10 : ℝ) < 30)⟩
  · intro x hx
    have a : dist (e x) (e p) < 10 := hx
    exact (dist_triangle (e x) (e p) (e q)).trans_lt
      (by linarith : dist (e x) (e p) + dist (e p) (e q) < 30)
  intro x hx
  have a : dist (e x) (e p) < 30 := hx
  exact (dist_triangle (e x) (e p) (e q)).trans_lt
      (by linarith : dist (e x) (e p) + dist (e p) (e q) < 200)

def Controls (tile : ι → UnitSquare) (δ C : ℝ) :=
  ∀ q p : Point, dist p q ≤ 5 → ∀ i, p ∈ (tile i).closedTile →
    min (tile i).inclination δ ≤ density tile δ C q

theorem density_controls :
    ∃ C ≥ (1 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → Controls tile δ C := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  obtain ⟨E, he, approx⟩ := exists_capField_error
  refine ⟨1 + 10 * A + E, by linarith, ?_⟩
  intro ι tile dis δ hp hs q p near i hi
  have nn := buffer_nonneg tile q
  have cost (x : Point) (hx : x ∈ Metric.closedBall q 5) : wasteAt tile x ≤ buffer tile q :=
    ENNReal.toReal_mono (localWaste_ne_top _ 30 q)
      (measure_mono (inter_subset_inter (shift_disk (Metric.mem_closedBall.mp hx)).1 Subset.rfl))
  have est (f : Point → ℝ) (cf : ContDiff ℝ 1 f)
      (gf : ∀ x, ‖fderiv ℝ f x‖ ≤ A * wasteAt tile x) :
      |f p - f q| ≤ A * buffer tile q * 5 := by
    rw [← Real.norm_eq_abs]
    apply le_trans ((convex_closedBall q (5 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => cf.differentiable_one x)
      (fun x hx => (gf x).trans (mul_le_mul_of_nonneg_left (cost x hx) ha.le))
      (Metric.mem_closedBall_self (by norm_num)) (Metric.mem_closedBall.mpr near))
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left near (by positivity)
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans ((norm_capVector hp hs q).trans_le
      (min_le_right ..))
  have x := est (signedField tile δ) ((contDiff_signedField tile dis hp).of_le (by simp))
    (fun p => (grad tile dis hp hs p).1)
  have y := est (smoothComponent tile (crossCap δ))
    ((smoothComponent_regular dis hp.le cross).1.of_le (by simp))
    (fun p => (grad tile dis hp hs p).2.1)
  have diff := (Complex.norm_le_abs_re_add_abs_im (capField tile δ p - capField tile δ q)).trans
    (add_le_add x y)
  have v := (abs_norm_sub_norm_le _ _).trans ((approx tile dis hp hs i _ hi).trans
    (mul_le_mul_of_nonneg_left (cost p (Metric.mem_closedBall.mpr near)) he.le))
  rw [norm_capVector hp hs] at v
  unfold density
  linarith only [nn, (abs_le.mp v).1, (abs_le.mp ((abs_norm_sub_norm_le _ _).trans diff)).2]

end SquarePacking.WastedSpace.SharpWaste.Charging
