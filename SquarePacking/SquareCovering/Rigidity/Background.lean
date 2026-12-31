module

public import SquarePacking.SquareCovering.Rigidity.DiagonalSum
public import SquarePacking.SquareCovering.Rigidity.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal mode of a smooth weight inside the target -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier

variable {n m : ℕ} {t : Fin n → UnitSquare} {L M s u : ℝ} {z : Point} {ψ : Point → ℂ}

theorem window_inside (hz : z ∈ interiorBand t L u m) : window z m ⊆ rect L L := by
  rintro p ⟨⟨px, qx⟩, py, qy⟩
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hz.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem ball_inside {d : ℝ} (hd : d < (m : ℝ)) : Metric.closedBall z d ⊆ window z m := by
  intro p hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  obtain ⟨a,b⟩ := max_le_iff.mp hp
  exact ⟨⟨by linarith [(abs_le.mp a).1], by linarith [(abs_le.mp a).2]⟩,
    by linarith [(abs_le.mp b).1], by linarith [(abs_le.mp b).2]⟩

private theorem tile_dist {q : UnitSquare} {p : Point} (hp : p ∈ q.closedTile) :
    dist p q.center < 1 := by
  have b := q.closedTile_subset_disk hp
  change dist (Complex.measurableEquivRealProd.symm p)
    (Complex.measurableEquivRealProd.symm q.center) < 1 at b
  rw [dist_eq_norm] at b
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt ((Complex.abs_re_le_norm _).trans_lt b) ((Complex.abs_im_le_norm _).trans_lt b)

theorem touching_inside (hm : 4 ≤ (m : ℝ))
    (supp : tsupport ψ ⊆ Metric.closedBall z ((m : ℝ) / 2))
    (q : UnitSquare) {x : Point} (mem : x ∈ q.closedTile) (hx : ψ x ≠ 0) :
    q.closedTile ⊆ window z m := by
  intro p hp
  have d : dist x z ≤ (m : ℝ) / 2 := supp (subset_tsupport ψ hx)
  have a := tile_dist mem
  rw [dist_comm] at a
  have e : dist p z < (m : ℝ) := by
    linarith only [d, a, hm, tile_dist hp, dist_triangle p q.center x, dist_triangle p x z]
  exact ball_inside e (Metric.mem_closedBall.mpr le_rfl)

private theorem support_directional (v : Point) :
    tsupport (directional v ψ) ⊆ tsupport ψ := by
  apply Subset.trans _ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  exact fun p hp he => hp (by rw [directional, he]; rfl)

/-- Enlarge the integration domain to an integer square before
integrating by parts. Both boundary terms vanish exactly. -/
theorem TestBounds.background (h : TestBounds ψ M s) (scale : s * m = 1)
    (side : window z m ⊆ rect L L) (supp : tsupport ψ ⊆ window z m) :
    ‖∫ p in rect L L, diagonal ψ p‖ ≤ 4 * M := by
  let k := ⌈L⌉₊
  have outer : rect L L ⊆ rect k k := Set.prod_mono
    (Icc_subset_Icc_right (Nat.le_ceil _)) (Icc_subset_Icc_right (Nat.le_ceil _))
  have eq (D : Set Point) (sub : window z m ⊆ D) :
      (∫ p in D, diagonal ψ p) = ∫ p, diagonal ψ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have off : ψ p = 0 := by_contra fun e => hp (sub (supp (subset_tsupport ψ e)))
    simp [diagonal, off]
  let X := directional (1, 0)
  let Y := directional (0, 1)
  let G (p : Point) := integerPrimitive 1 p.1 * integerPrimitive 1 p.2 * Y (X ψ) p
  have red := rectangle_background_identity k k (m := 1) (n := 1) (by decide) (by decide)
    (C := fun _ => 1) contDiff_const h.smooth
  have zero (v p : Point) : directional v (fun _ => 1) p = 0 := by simp [directional]
  have aux : (∫ p in rect k k, diagonal ψ p) = ∫ p in rect k k, G p := by
    simpa only [diagonal, planeMode, G, X, Y, zero, one_mul, mul_one, mul_assoc,
      mul_zero, zero_mul, integral_zero, add_zero, sub_zero] using red
  have off (p : Point) (hp : p ∉ window z m) : G p = 0 := by
    have e : p ∉ tsupport (X ψ) := fun he => hp (supp (support_directional _ he))
    simp [G, Y, directional, fderiv_of_notMem_tsupport ℝ e]
  rw [eq _ side, ← eq _ (side.trans outer), aux,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => off p
      (fun e => hp (outer (side e)))), ← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  have le (x : ℝ) : ‖integerPrimitive 1 x‖ ≤ 1 := by
    simpa using norm_integerPrimitive_le (m := 1) (by decide) x
  have comp (p : Point) (_ : p ∈ window z m) : ‖G p‖ ≤ M * s ^ 2 := by
    unfold G
    rw [norm_mul, norm_mul]
    have bound := (mul_le_of_le_one_left (norm_nonneg (integerPrimitive 1 p.2))
      (le p.1)).trans (le p.2)
    exact (mul_le_of_le_one_left (norm_nonneg _) bound).trans (h.dxy _)
  apply (norm_setIntegral_le_of_norm_le_const (window_finite z m).lt_top comp).trans_eq
  rw [window, Measure.volume_eq_prod, measureReal_prod_prod, span_length, span_length]
  linear_combination 4 * M * (congrArg (fun x : ℝ => x ^ 2) scale)

end Rigidity

end SquarePacking.SquareCovering
