module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceOverlap
public import SquarePacking.WastedSpace.SharpWaste.Gap.Occupied
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging one exceptional set for the end rectangles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace TraceGrid

variable {J : Finset (ℕ × ℕ)} {Y : ℕ × ℕ → ℝ} {d s γ : ℝ}

theorem measurable_tube (d s γ : ℝ) (j : ℕ) (y : ℝ) :
    MeasurableSet (tube d s γ j y) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Count the exceptional area only where a selected rectangle meets
it. This applies simultaneously to low area and failed flatness tests. -/
theorem exceptions (pd : 0 < d) (hs : |s| ≤ d) (small : 196 * |γ| ≤ 1)
    (sep : ∀ k ∈ J, ∀ l ∈ J, k.2 = l.2 → k.1 ≠ l.1 → 14 * d < |Y k - Y l|)
    {E : Set Point} (fin : volume E ≠ ∞) :
    (∑ k ∈ J, volume.real (E ∩ tube d s γ k.2 (Y k))) ≤ 7 * volume.real E := by
  let Q := fun k => tube d s γ k.2 (Y k)
  let f := fun k => (Q k).indicator (fun _ => (1 : ℝ))
  have int (k) (_ : k ∈ J) : IntegrableOn (f k) E := by
    exact (integrableOn_const fin).indicator (measurable_tube ..)
  have cost := integral_mono (integrable_finsetSum J int)
    (integrableOn_const (C := (7 : ℝ)) fin)
    (fun z => overlap pd hs small sep (Q := Q) (fun _ _ => Subset.rfl) z)
  have eq (k) (_ : k ∈ J) : ∫ z in E, f k z = volume.real (E ∩ Q k) := by
    unfold f
    rw [setIntegral_indicator (show MeasurableSet (Q k) from measurable_tube ..),
      setIntegral_const,smul_eq_mul,mul_one]
  rw [integral_finsetSum J int,Finset.sum_congr rfl eq,setIntegral_const,smul_eq_mul,
    mul_comm] at cost
  exact cost

variable {n : ℕ} {L σ δ : ℝ} {P : Packing (Fin n) L L}

/-- Use the same high indicator as the occupation estimates. -/
theorem tiles (shape : PhaseAngles P δ σ γ) :
    ∃ H : Finset (Fin n), (∀ i ∈ H, (P.tile i).signedAngle = γ) ∧
      (∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) ∧
      ∀ z, high P .vertical |γ| z = 1 → z ∈ ⋃ i ∈ H, (P.tile i).openTile := by
  classical
  let H := Finset.univ.filter fun i => (P.tile i).inclination = |γ|
  have pos := shape.1.trans_le shape.2.1
  refine ⟨H,?_,?_,?_⟩
  · intro i hi
    rcases shape.2.2.2 i with low|eq
    · linarith [show (P.tile i).inclination = |γ| from (Finset.mem_filter.mp hi).2,shape.2.1]
    exact eq
  · intro i hi
    rcases shape.2.2.2 i with low|eq
    · linarith [shape.2.1]
    exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [← UnitSquare.abs_signedAngle,eq]⟩))
  intro z hz
  obtain ⟨_,i,h,eq⟩ := high_mem pos hz
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩,h⟩

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
