module

public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.Geometry.Basic
import Mathlib.MeasureTheory.Integral.Average

/-! # Two-dimensional sections near a square face of the container -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

variable {m : ℕ}

/-- Insert planar coordinates after the `m` fixed wall coordinates. -/
def faceCoordinates (m : ℕ) : Point m × SquarePacking.Point ≃ᵐ Point (m + 2) :=
  (((MeasurableEquiv.refl (Point m)).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin 2 => ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem faceCoordinates_apply (r : Point m) (p : SquarePacking.Point) (i : Fin m ⊕ Fin 2) :
    faceCoordinates m (r,p) (finSumFinEquiv i) = Sum.elim r (![p.1,p.2] : Point 2) i := by
  change (finSumFinEquiv.piCongrLeft (fun _ => ℝ) _) (finSumFinEquiv i) = _
  rw [Equiv.piCongrLeft_apply_apply]
  cases i <;> rfl

theorem measurePreserving_faceCoordinates (m : ℕ) : MeasurePreserving (faceCoordinates m) := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 2) => ℝ) finSumFinEquiv).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin 2 => ℝ)).comp
    ((MeasurePreserving.id volume).prod ((volume_preserving_finTwoArrow ℝ).symm _)))

def faceSection (r : Point m) (S : Set (Point (m + 2))) : Set SquarePacking.Point :=
  (fun p => faceCoordinates m (r, p)) ⁻¹' S

theorem measurableSet_faceSection {S : Set (Point (m + 2))} (hS : MeasurableSet S) (r : Point m) :
    MeasurableSet (faceSection r S) :=
  hS.preimage ((faceCoordinates m).measurable.comp (measurable_const.prodMk measurable_id))

theorem measurable_volume_faceSection {S : Set (Point (m + 2))} (hS : MeasurableSet S) :
    Measurable (fun r => volume (faceSection r S)) :=
  measurable_measure_prodMk_left (hS.preimage (faceCoordinates m).measurable)

theorem volume_eq_lintegral_faceSection {S : Set (Point (m + 2))} (hS : MeasurableSet S) :
    volume S = ∫⁻ r, volume (faceSection r S) := by
  rw [← (measurePreserving_faceCoordinates m).measure_preimage hS.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply (hS.preimage (faceCoordinates m).measurable)]
  rfl

/-- Parameters of sections between a quarter and three quarters of a unit from each wall. -/
def faceWindow (m : ℕ) : Set (Point m) := Icc (fun _ => 1 / 4) (fun _ => 3 / 4)

theorem volume_faceWindow (m : ℕ) : volume (faceWindow m) = (2 : ℝ≥0∞)⁻¹ ^ m := by
  rw [faceWindow, Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [show (3 / 4 - 1 / 4 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem faceSection_container {x : ℝ} {r : Point m} (hr : r ∈ container m x) :
    faceSection r (container (m + 2) x) = rect x x := by
  ext p
  change ((∀ i, 0 ≤ faceCoordinates m (r, p) i) ∧ ∀ i, faceCoordinates m (r, p) i ≤ x) ↔ _
  rw [(@finSumFinEquiv m 2).surjective.forall, (@finSumFinEquiv m 2).surjective.forall]
  simp only [faceCoordinates_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_two]
  change ((∀ i, 0 ≤ r i) ∧ 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ (∀ i, r i ≤ x) ∧ p.1 ≤ x ∧ p.2 ≤ x ↔ _
  change _ ↔ (0 ≤ p.1 ∧ p.1 ≤ x) ∧ (0 ≤ p.2 ∧ p.2 ≤ x)
  exact ⟨fun h => ⟨⟨h.1.2.1, h.2.2.1⟩, h.1.2.2, h.2.2.2⟩,
    fun h => ⟨⟨hr.1, h.1.1, h.2.1⟩, hr.2, h.1.2, h.2.2⟩⟩

namespace Packing

variable {d : ℕ} {ι : Type*} {x : ℝ}

def uncovered (P : Packing d ι x) : Set (Point d) :=
  container d x \ ⋃ i, (P.tile i).openTile

theorem measurableSet_uncovered (P : Packing d ι x) : MeasurableSet P.uncovered :=
  measurableSet_Icc.diff (isOpen_iUnion fun i => (P.tile i).isOpen_openTile).measurableSet

theorem volumeReal_uncovered [Fintype ι] (P : Packing d ι x) (hx : 0 ≤ x) :
    volume.real P.uncovered = x ^ d - Fintype.card ι := by
  have h := iUnion_subset fun i => (P.tile i).openTile_subset_closedTile.trans (P.contained i)
  rw [uncovered, measureReal_sdiff h
    (isOpen_iUnion fun i => (P.tile i).isOpen_openTile).measurableSet isCompact_Icc.measure_ne_top,
    measureReal_iUnion_fintype P.disjoint (fun i => (P.tile i).isOpen_openTile.measurableSet)
      (by simp)]
  · simp [measureReal_def, volume_container, ← ENNReal.ofReal_pow hx,
      ENNReal.toReal_ofReal (pow_nonneg hx d)]

/-- A single exceptional set suffices to discard the boundaries of every tile. -/
def tileBoundaries (P : Packing d ι x) : Set (Point d) :=
  ⋃ i, (P.tile i).closedTile \ (P.tile i).openTile

theorem measurableSet_tileBoundaries [Countable ι] (P : Packing d ι x) :
    MeasurableSet P.tileBoundaries :=
  MeasurableSet.iUnion fun i =>
    (P.tile i).isClosed_closedTile.measurableSet.diff (P.tile i).isOpen_openTile.measurableSet

theorem volume_tileBoundaries [Countable ι] (P : Packing d ι x) : volume P.tileBoundaries = 0 := by
  apply measure_iUnion_null
  intro i
  rw [measure_sdiff (P.tile i).openTile_subset_closedTile
    (P.tile i).isOpen_openTile.measurableSet.nullMeasurableSet (by simp)]
  simp

/-- There is a slice with uncovered area at most `2^m` times the packing waste.
On the very same slice all tile boundaries have zero planar area. -/
theorem exists_faceSection_le [Fintype ι] (P : Packing (m + 2) ι x) (hx : 0 ≤ x) :
    ∃ r ∈ faceWindow m, volume (faceSection r P.tileBoundaries) = 0 ∧
      volume.real (faceSection r P.uncovered) ≤ (2 : ℝ) ^ m * (x ^ (m + 2) - Fintype.card ι) := by
  let f (r : Point m) := volume (faceSection r P.uncovered)
  let bad := {r : Point m | volume (faceSection r P.tileBoundaries) ≠ 0}
  have hbad : volume bad = 0 := by
    have hb := P.volume_tileBoundaries
    rw [volume_eq_lintegral_faceSection P.measurableSet_tileBoundaries] at hb
    exact (lintegral_eq_zero_iff' (measurable_volume_faceSection P.measurableSet_tileBoundaries
      |>.aemeasurable)).mp hb
  let I := faceWindow m \ bad
  have hI : volume I = (2 : ℝ≥0∞)⁻¹ ^ m := by
    rw [show volume I = volume (faceWindow m) from measure_sdiff_null hbad, volume_faceWindow]
  obtain ⟨r, hr, h⟩ := exists_le_setLAverage (μ := volume) (s := I)
    (by rw [hI]; exact pow_ne_zero _ (by simp)) (by rw [hI]; finiteness)
    (measurable_volume_faceSection P.measurableSet_uncovered).aemeasurable
  refine ⟨r, hr.1, not_ne_iff.mp hr.2, ?_⟩
  rw [setLAverage_eq, hI, div_eq_mul_inv, ENNReal.inv_pow, inv_inv] at h
  have hInt : (∫⁻ z in I, f z) ≤ volume P.uncovered := by
    rw [volume_eq_lintegral_faceSection P.measurableSet_uncovered]
    apply setLIntegral_le_lintegral
  have hfull : f r ≤ volume P.uncovered * 2 ^ m :=
    h.trans (mul_le_mul_left (a := (2 : ℝ≥0∞) ^ m) hInt)
  have hfinite : volume P.uncovered ≠ ∞ :=
    (measure_mono (s := P.uncovered) (t := container (m + 2) x) sdiff_subset).trans_lt
      isCompact_Icc.measure_lt_top |>.ne
  have hh := ENNReal.toReal_mono (show volume P.uncovered * 2 ^ m ≠ ∞ by finiteness) hfull
  simpa only [f, ← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    P.volumeReal_uncovered hx, mul_comm] using hh

end Packing
end SquarePacking.HypercubePacking
