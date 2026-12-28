module

public import SquarePacking.WastedSpace.Transition.SlitTest
public import SquarePacking.WastedSpace.TiltScales.GridEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping only holes near low-inclination tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open TiltScales

variable {k n : ℕ} {r t : ℝ}

/-- Cells may meet a tile of the exterior grid. This includes the partial
cells along the top and right walls. -/
def lowCells (P : Packing (Fin n) (k + r) (k + r)) (t : ℝ) : Set Point :=
  ⋃ i, ⋃ (_ : ∃ j, (((integerGrid (k + 1) (k + 1)).tile i).closedTile ∩
      (P.pinwheelCompletion j).closedTile).Nonempty ∧ (P.pinwheelCompletion j).inclination < t),
    ((integerGrid (k + 1) (k + 1)).tile i).closedTile

theorem measurable_lowCells (P : Packing (Fin n) (k + r) (k + r)) (t : ℝ) :
    MeasurableSet (lowCells P t) := by
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    ((integerGrid (k + 1) (k + 1)).tile i).isClosed_closedTile.measurableSet

/-- Rewrite the deficit of a complementary weight as a signed integral. -/
private theorem complement (f : Point → ℝ) (mf : Measurable f) (B : ℝ) (bd : ∀ z, |f z| ≤ B)
    {S : Set Point} (fin : volume S ≠ ⊤) :
    volume.real S - (∫ z in S, 1 - f z) = ∫ z in S, f z := by
  have fi : IntegrableOn f S := IntegrableOn.of_bound (lt_top_iff_ne_top.mpr fin)
    mf.aestronglyMeasurable B (ae_of_all _ fun z => by simpa using bd z)
  rw [integral_sub (integrableOn_const fin) fi, setIntegral_const, smul_eq_mul, mul_one]
  ring

/-- Signed cell cancellation with a localized exceptional set. The error
uses only the absolute integral on one cell and the *signed* integrals on
the full integer grid. -/
theorem localize :
    ∃ D > (0 : ℝ), ∀ {k n : ℕ} {r t M : ℝ}, 0 ≤ r → r ≤ 1 → 0 < t →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) (f : Point → ℝ) (A : Set Point),
    Measurable f → MeasurableSet A → (∃ B, ∀ z, |f z| ≤ B) →
    (∀ z, f z ≤ A.indicator (fun _ => (1 : ℝ)) z) → 0 ≤ M →
    (∀ i, (∫ z in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, |f z|) ≤ M) →
    (∫ z in rect (k + r) (k + r), f z) ≤
      volume.real (P.uncovered ∩ (A ∩ lowCells P t)) +
      (∑ i, (1 - tiltCutoff t (P.tile i)) * ∫ z in (P.tile i).closedTile, f z) +
      D * M * P.waste / t +
      ∑ i, |∫ z in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, f z| := by
  obtain ⟨η, C, hη, hC, stab⟩ := AboveInt.exists_slit_orientation_stability.{0}
  refine ⟨C * (diskArea 12).toReal + 1, by positivity, ?_⟩
  rintro k n r t M hr hu ht P f A mf ma ⟨B,bd⟩ hit hm cell
  have ha : 0 ≤ (k : ℝ) + r := by positivity
  have ms := ma.inter (measurable_lowCells P t)
  have h : ∀ z, 0 ≤ 1 - f z := by
    intro z
    apply sub_nonneg.mpr
    apply (hit z).trans
    by_cases hz : z ∈ A <;> simp [hz]
  have cut := localized_cell_balance (σ := 0) (S := C / t) hr hu P (fun z => 1 - f z)
    (measurable_const.sub mf)
    ⟨1 + B, fun z => (abs_sub ..).trans (by rw [abs_one]; exact add_le_add le_rfl (bd _))⟩
    h (by simpa only [sub_sub_cancel] using cell) hm (by positivity)
    (tiltCutoff t) (tiltCutoff_mem ht) (fun q hq => by simp [tiltCutoff, hq])
    _ ms (le_refl 1)
    (fun i j meet low z hz outside => by
      have small : (P.pinwheelCompletion j).inclination < t := by
        simpa [tiltCutoff, min_lt_iff, div_lt_iff₀ ht] using low
      have mem : z ∈ lowCells P t := mem_iUnion.mpr
        ⟨i, mem_iUnion.mpr ⟨⟨j,meet,small⟩,hz⟩⟩
      have miss : z ∉ A := fun h => outside ⟨h,mem⟩
      have neg := hit z
      rw [indicator_of_notMem miss] at neg
      linarith)
    (fun z i j hi hj => by
      have e := stab _ P.pinwheelCompletion (P.pinwheelCompletion_disjoint ha ha)
        le_rfl hη.le z i j hi hj
      exact (tiltCutoff_oscillation ht _ _).trans
        ((div_le_div_of_nonneg_right e ht.le).trans_eq (by ring)))
  have tile (q : UnitSquare) : 1 - (∫ z in q.closedTile, 1 - f z) = ∫ z in q.closedTile, f z := by
    simpa [measureReal_def] using complement f mf B bd (S := q.closedTile) (by simp)
  simp only [tile, mul_one] at cut
  have whole := complement f mf B bd (S := rect (k + r) (k + r))
    (by rw [Packing.volume_rect ha]; exact ENNReal.ofReal_ne_top)
  have split := measureReal_inter_add_sdiff ms (P.volume_uncovered ha ▸ ENNReal.ofReal_ne_top :
    volume P.uncovered ≠ ⊤)
  rw [measureReal_def, Packing.volume_rect ha, ENNReal.toReal_ofReal (mul_nonneg ha ha)] at whole
  rw [measureReal_def (s := P.uncovered), P.volume_uncovered ha,
    ENNReal.toReal_ofReal (P.waste_nonneg ha ha)] at split
  have err : M * (C / t) * (diskArea 12).toReal * AboveInt.nonSlitWaste P 0 ≤
      (C * (diskArea 12).toReal + 1) * M * P.waste / t := by
    apply (mul_le_mul_of_nonneg_left (nonSlitWaste_le_waste P ha 0) (by positivity :
      0 ≤ M * (C / t) * (diskArea 12).toReal)).trans
    have hw := P.waste_nonneg ha ha
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ht.le
    linarith only [mul_nonneg hm hw]
  simp only [Packing.waste, Fintype.card_fin] at split err ⊢
  linarith only [cut, whole, split, err]

end SquarePacking.WastedSpace.Transition
