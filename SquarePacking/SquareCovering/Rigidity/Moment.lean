module

public import SquarePacking.SquareCovering.Rigidity.Background
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed diagonal moment of the owner phases in a regular window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier

variable {n m : ℕ} {t : Fin n → UnitSquare} {L M s u : ℝ} {z : Point} {ψ : Point → ℂ}

def moment (t : Fin n → UnitSquare) (L : ℝ) (ψ : Point → ℂ) :=
  ∑ i, centerMode (t i) 1 1 * ∫ p in owned t L i, ψ p

/-- Remove overlap only after the full-tile identities have been used.
The same bound controls the mode and the reference-angle term. -/
private theorem owner_error (c : Covers t (rect L L)) (w : WindowBounds t L z m)
    {S : Finset (Fin n)} (inside : ∀ i ∈ S, (t i).closedTile ⊆ window z m)
    {F : Fin n → Point → ℂ} (hi : ∀ i, Continuous (F i))
    (bd : ∀ i p, ‖F i p‖ ≤ M) (pos : 0 ≤ M)
    (miss : ∀ i ∉ S, ∀ p ∈ (t i).closedTile, F i p = 0) :
    ‖(∑ i ∈ S, ∫ p in (t i).closedTile, F i p) -
      ∑ i, ∫ p in owned t L i, F i p‖ ≤ M := by
  have eq := Finset.sum_subset (Finset.subset_univ S)
    (f := fun i => ∫ p in owned t L i, F i p) (fun i _ out =>
      setIntegral_eq_zero_of_forall_eq_zero fun p hp => miss i out p (owned_subset t L i hp).2)
  rw [← eq, ← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have each (i : Fin n) (_ : i ∈ S) :
      ‖(∫ p in (t i).closedTile, F i p) - ∫ p in owned t L i, F i p‖ ≤
        M * volume.real (remainder t L i) := by
    have fit : IntegrableOn (F i) (t i).closedTile :=
      (hi i).continuousOn.integrableOn_compact (t i).isCompact_closedTile
    rw [← setIntegral_sdiff (measurable_owned t L i) fit
      ((owned_subset t L i).trans inter_subset_right)]
    exact norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono sdiff_subset)
      (by simp)) (fun p _ => bd i p)
  apply (Finset.sum_le_sum each).trans
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right pos (remainder_bill c w inside)

theorem WindowBounds.moment_bound (w : WindowBounds t L z m) (c : Covers t (rect L L))
    (hz : z ∈ interiorBand t L u m) (hm : 4 ≤ (m : ℝ))
    (h : TestBounds ψ M s) (hs : 0 ≤ s) (scale : s * m = 1)
    (supp : tsupport ψ ⊆ Metric.closedBall z ((m : ℝ) / 2)) :
    let r := meshTilt t L z
    r ^ 2 * ‖moment t L ψ‖ ≤ M * (160006 + 360 * m * r + 44000 * m ^ 2 * r ^ 3) := by
  classical
  intro r
  let S := Finset.univ.filter fun i => (t i).closedTile ⊆ window z m
  have inside (i : Fin n) (e : i ∈ S) := (Finset.mem_filter.mp e).2
  have off (i : Fin n) (e : i ∉ S) (p : Point) (hp : p ∈ (t i).closedTile) : ψ p = 0 := by
    by_contra nonzero
    exact e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, touching_inside hm supp _ hp nonzero⟩)
  let A := ∑ i ∈ S, ∫ p in (t i).closedTile, diagonal ψ p
  let B := ∑ i ∈ S, response ψ (t i)
  have ca : Continuous (diagonal ψ) := h.smooth.continuous.mul (continuous_planeMode 1 1)
  have diff : ‖A - ∫ p in rect L L, diagonal ψ p‖ ≤ M := by
    have own (i : Fin n) : IntegrableOn (diagonal ψ) (owned t L i) :=
      (ca.continuousOn.integrableOn_compact (t i).isCompact_closedTile).mono_set
        ((owned_subset t L i).trans inter_subset_right)
    have sum : (∫ p in rect L L, diagonal ψ p) =
        ∑ i, ∫ p in owned t L i, diagonal ψ p := by
      have e := integral_biUnion_finset Finset.univ (s := owned t L) (μ := volume)
        (f := diagonal ψ) (fun i _ => measurable_owned t L i)
        (fun _ _ _ _ ne => owned_disjoint t L ne) (fun i _ => own i)
      simpa [c.union_owned] using e
    rw [sum]
    exact owner_error c w inside (F := fun _ => diagonal ψ) (fun _ => ca)
      (fun _ => h.diagonal_le) h.pos fun i e p hp => by simp [diagonal, off i e p hp]
  have base := h.background scale (window_inside hz)
    (supp.trans (ball_inside (by linarith only [hm])))
  have normA : ‖A‖ ≤ 5 * M := by
    linarith only [diff, base, norm_le_norm_sub_add A (∫ p in rect L L, diagonal ψ p)]
  have diff' : ‖B - moment t L ψ‖ ≤ M := by
    have e := owner_error c w inside (F := fun i p => centerMode (t i) 1 1 * ψ p)
      (fun i => continuous_const.mul h.smooth.continuous) (fun i p => by
        rw [norm_mul, centerMode, norm_planeMode, one_mul]
        exact h.height p) h.pos (fun i e p hp => by rw [off i e p hp, mul_zero])
    simp_rw [integral_const_mul] at e
    exact e
  have err := w.diagonal_sum h hs scale (by linarith only [hm]) inside
  have col : ‖r ^ 2 • B‖ ≤ ‖A + r ^ 2 • B‖ + ‖A‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (A + r ^ 2 • B) A
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at col
  have le : ‖moment t L ψ‖ ≤ M + ‖B‖ := by
    rw [norm_sub_rev] at diff'
    exact (norm_le_norm_sub_add _ B).trans (add_le_add diff' le_rfl)
  have one : r ^ 2 ≤ 1 :=
    pow_le_one₀ (meshTilt_range t L z).1 (meshTilt_range t L z).2
  linarith only [normA, col, err, mul_le_mul_of_nonneg_right one h.pos,
    mul_le_mul_of_nonneg_left le (sq_nonneg r)]

/-- For a normalized smooth weight of height at most `C / m²`,
a sufficiently wide window and a sufficiently small band make the
two center phases detectably incoherent. -/
theorem WindowBounds.moment_small (w : WindowBounds t L z m) (c : Covers t (rect L L))
    (hz : z ∈ interiorBand t L u m) (hm : 4 ≤ (m : ℝ))
    (h : TestBounds ψ M s) (hs : 0 ≤ s) (scale : s * m = 1)
    (supp : tsupport ψ ⊆ Metric.closedBall z ((m : ℝ) / 2))
    {C : ℝ} (hc : 1 ≤ C) (size : M * m ^ 2 ≤ C)
    (wide : 4000000 * C ≤ u * m) (small : 4000000 * C * u ≤ 1) :
    ‖moment t L ψ‖ ≤ 1 / 4 := by
  let r := meshTilt t L z
  have low : u / 2 < r := hz.1.2.1
  have high : r ≤ u := hz.1.2.2
  have big : 2000000 * C ≤ m * r := by
    linarith only [wide, mul_le_mul_of_nonneg_right low.le (Nat.cast_nonneg m)]
  have a : 1 ≤ (m : ℝ) * r := by linarith only [hc, big]
  have b : 4000000 * C * r ≤ 1 := by
    linarith only [small, mul_le_mul_of_nonneg_left high (zero_le_one.trans hc)]
  have pos := zero_lt_one.trans_le a
  have e : 0 ≤ r := (meshTilt_range t L z).1
  have est := w.moment_bound c hz hm h hs scale supp
  have md := mul_le_mul_of_nonneg_left est (sq_nonneg (m : ℝ))
  have cost := mul_le_mul_of_nonneg_right size (by positivity :
    0 ≤ 160006 + 360 * (m : ℝ) * r + 44000 * m ^ 2 * r ^ 3)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  linarith only [md, cost, big, mul_le_mul_of_nonneg_right big pos.le,
    mul_le_mul_of_nonneg_right b (sq_nonneg (m * r : ℝ)), sq_nonneg (m * r - 1 : ℝ),
    one_le_pow₀ a (n := 2), mul_le_mul_of_nonneg_left a (zero_le_one.trans hc)]

end Rigidity

end SquarePacking.SquareCovering
