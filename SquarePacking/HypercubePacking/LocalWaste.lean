module

public import SquarePacking.HypercubePacking.FaceSections
import Mathlib.MeasureTheory.Measure.Real

/-! # Bounded overlap for unused volume near tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

variable {d : ℕ}

/-- A unit hypercube is contained in the Euclidean ball of radius `√d / 2`
about its center, for every orthogonal orientation. -/
theorem UnitCube.norm_sub_center_le {q : UnitCube d} {p : Point d} (hp : p ∈ q.closedTile) :
    ‖(WithLp.toLp 2 (p - q.center) : Euclidean d)‖ ≤ Real.sqrt d / 2 := by
  let v : Euclidean d := WithLp.toLp 2 (p - q.center)
  have h (j : Fin d) : |((q.orientation.symm v).ofLp j)| ≤ 1 / 2 := mem_closedTile.mp hp j
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => (sq_le_sq₀
    (abs_nonneg _) (show 0 ≤ (1 / 2 : ℝ) by norm_num)).mpr (h j)
  simp only [sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← EuclideanSpace.real_norm_sq_eq, q.orientation.symm.norm_map] at hs
  change ‖v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  nlinarith only [hs, Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- An axis-aligned neighborhood of a tile center. Enlarging a ball to such a box
only increases the unused volume available to charge to a tile. -/
def centerBox (p : Point d) (R : ℝ) : Set (Point d) :=
  Icc (fun j => p j - R) (fun j => p j + R)

theorem mem_centerBox {p q : Point d} {R : ℝ} : p ∈ centerBox q R ↔ ∀ j, |p j - q j| ≤ R := by
  change ((∀ j, q j - R ≤ p j) ∧ ∀ j, p j ≤ q j + R) ↔ _
  simp only [abs_le, forall_and]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> intro j <;> linarith [h₁ j,h₂ j]

theorem volume_centerBox (p : Point d) (R : ℝ) :
    volume (centerBox p R) = ENNReal.ofReal (2*R) ^ d := by
  rw [centerBox, Real.volume_Icc_pi]
  simp [show ∀ j, p j + R - (p j - R) = 2*R from fun j => by ring]

/-- Even a strongly tilted tile cuts out at most `d` units of area on a
coordinate two-plane. The cut lies in a square of side `√d`. -/
theorem UnitCube.faceSection_area_le_dimension {m : ℕ} (q : UnitCube (m + 2)) (r : Point m) :
    volume.real (faceSection r q.closedTile) ≤ (m + 2 : ℕ) := by
  let ix : Fin (m + 2) := finSumFinEquiv (Sum.inr (0 : Fin 2))
  let iy : Fin (m + 2) := finSumFinEquiv (Sum.inr (1 : Fin 2))
  let R := Real.sqrt (m + 2 : ℕ) / 2
  let B := Icc (q.center ix - R) (q.center ix + R) ×ˢ Icc (q.center iy - R) (q.center iy + R)
  have inc : faceSection r q.closedTile ⊆ B := by
    intro p hp
    let v := faceCoordinates m (r, p)
    have h (k) : |v k - q.center k| ≤ R :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (v - q.center)) k).trans (norm_sub_center_le hp)
    have hx := abs_le.mp (h ix)
    have hy := abs_le.mp (h iy)
    simp only [v, ix, iy, faceCoordinates_apply, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx hy
    change -R ≤ p.1 - q.center ix ∧ p.1 - q.center ix ≤ R at hx
    change -R ≤ p.2 - q.center iy ∧ p.2 - q.center iy ≤ R at hy
    change (q.center ix - R ≤ p.1 ∧ p.1 ≤ q.center ix + R) ∧
      q.center iy - R ≤ p.2 ∧ p.2 ≤ q.center iy + R
    constructor <;> constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  have hB : volume.real B = (m + 2 : ℕ) := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    have h (z : ℝ) : z + R - (z - R) = Real.sqrt (m + 2 : ℕ) := by dsimp [R]; ring
    rw [h, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← sq,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (measureReal_mono (μ := volume) inc
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top).trans_eq hB

namespace Packing

variable {ι : Type*} [Fintype ι] {x : ℝ}

omit [Fintype ι] in
theorem centerBox_multiplicity_le (P : Packing d ι x) (r : Point d) (R : ℝ)
    (s : Finset ι) (hs : ∀ i ∈ s, r ∈ centerBox (P.tile i).center R) :
    (s.card : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (R + Real.sqrt d / 2)) ^ d := by
  classical
  have hsub : (⋃ i ∈ s, (P.tile i).openTile) ⊆ centerBox r (R + Real.sqrt d / 2) := by
    refine iUnion₂_subset fun i hi p hp => mem_centerBox.mpr fun j => ?_
    have hr := mem_centerBox.mp (hs i hi) j
    have hn := UnitCube.norm_sub_center_le ((P.tile i).openTile_subset_closedTile hp)
    have hc : |p j - (P.tile i).center j| ≤ Real.sqrt d / 2 :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (p - (P.tile i).center)) j).trans hn
    rw [abs_le] at hr hc ⊢
    constructor <;> linarith [hr.1,hr.2,hc.1,hc.2]
  have h := measure_mono (μ := volume) hsub
  rwa [measure_biUnion_finset (fun i _ j _ hij => P.disjoint hij)
    (fun i _ => (P.tile i).isOpen_openTile.measurableSet), volume_centerBox,
    Finset.sum_congr rfl (fun i _ => (P.tile i).volume_openTile), Finset.sum_const, nsmul_one] at h

/-- The sum of unused volumes in fixed-radius tile neighborhoods is bounded by
a dimension-dependent multiple of the total unused volume. -/
theorem sum_localWaste_le (P : Packing d ι x) {R : ℝ} (hR : 0 ≤ R) :
    ∑ i, volume.real (centerBox (P.tile i).center R ∩ P.uncovered) ≤
      (2 * (R + Real.sqrt d / 2)) ^ d * volume.real P.uncovered := by
  classical
  let B (i : ι) := centerBox (P.tile i).center R
  let J := ENNReal.ofReal (2 * (R + Real.sqrt d / 2)) ^ d
  have eqInt (i : ι) : volume (B i ∩ P.uncovered) =
      ∫⁻ p in P.uncovered, (B i).indicator (fun _ => (1 : ℝ≥0∞)) p := by
    rw [lintegral_indicator (show MeasurableSet (B i) from measurableSet_Icc)]
    simp [Measure.restrict_apply, show MeasurableSet (B i) from measurableSet_Icc]
  have h : ∑ i, volume (B i ∩ P.uncovered) ≤ J * volume P.uncovered := by
    simp_rw [eqInt]
    rw [← lintegral_finsetSum _ (fun i _ => measurable_const.indicator
      (show MeasurableSet (B i) from measurableSet_Icc))]
    calc
      _ ≤ ∫⁻ _ in P.uncovered, J := by
        apply lintegral_mono
        intro p
        simp only [Set.indicator, Finset.sum_boole]
        exact P.centerBox_multiplicity_le p R _ fun i hi => (Finset.mem_filter.mp hi).2
      _ = _ := by simp
  have hu : volume P.uncovered ≠ ∞ :=
    (measure_mono (s := P.uncovered) (t := container d x) sdiff_subset).trans_lt
      isCompact_Icc.measure_lt_top |>.ne
  have hJ : J ≠ ∞ := by dsimp [J]; finiteness
  have hfin (i : ι) : volume (B i ∩ P.uncovered) ≠ ∞ :=
    (measure_mono inter_subset_right).trans_lt hu.lt_top |>.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hJ hu) h
  simpa only [J,B,ENNReal.toReal_sum (fun i _ => hfin i), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (R + Real.sqrt d / 2)), measureReal_def] using hr

end Packing
end SquarePacking.HypercubePacking
