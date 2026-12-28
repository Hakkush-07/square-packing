module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalLock
import Mathlib.Tactic.Linarith

/-! # Board regions with space for the rotated rectangle and flatness tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- A target and its enlargement in board coordinates. The four
endpoints describe one intermediate rectangle in the high frame. -/
structure PhasePatch where
  target : Set Point
  outer : Set Point
  a : ℝ
  b : ℝ
  l : ℝ
  u : ℝ

namespace PhasePatch

variable {n : ℕ} {L γ R r : ℝ} {P : Packing (Fin n) L L} {H : Finset (Fin n)} {Q : PhasePatch}

def middle (Q : PhasePatch) (γ : ℝ) := region γ Q.a Q.b Q.l Q.u

def padded (Q : PhasePatch) (γ : ℝ) :=
  region γ (Q.a - 10) (Q.b + 10) (Q.l - 10) (Q.u + 10)

/-- R bounds both side lengths. The radius r is M/e in the flatness test. -/
structure Fits (Q : PhasePatch) (L γ R r : ℝ) : Prop where
  width : 0 < Q.b - Q.a
  tall : 2 * halfHeight γ ≤ Q.u - Q.l
  size : max (Q.b - Q.a) (Q.u - Q.l) ≤ R
  inside : Q.target ⊆ Q.middle γ
  pad : Q.padded γ ⊆ Q.outer
  cover : ∀ z ∈ Q.middle γ, box z r ⊆ Q.outer
  measurable : MeasurableSet Q.outer
  board : Q.outer ⊆ rect L L

theorem Fits.finite (f : Q.Fits L γ R r) : volume Q.outer ≠ ∞ :=
  measure_ne_top_of_subset f.board (isCompact_Icc.prod isCompact_Icc).measure_ne_top

theorem Fits.sub (f : Q.Fits L γ R r) : Q.middle γ ⊆ Q.outer := by
  apply Subset.trans _ f.pad
  exact preimage_mono (prod_mono (Icc_subset_Icc (by linarith) (by linarith))
    (Icc_subset_Icc (by linarith) (by linarith)))

theorem Fits.area (f : Q.Fits L γ R r) :
    (Q.b - Q.a) * (Q.u - Q.l) ≤ volume.real Q.outer := by
  have mid := measureReal_mono f.sub f.finite
  have hu : 0 ≤ Q.u - Q.l := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (show 0 ≤ halfHeight γ from abs_nonneg _)).trans f.tall
  rwa [measureReal_def,middle,region_volume,← measureReal_def,
    rectangle_area (sub_nonneg.mp f.width.le) (sub_nonneg.mp hu)] at mid

/-- This is the uncovered region used by the local waste test (10). -/
def holes (Q : PhasePatch) (P : Packing (Fin n) L L) :=
  Q.outer ∩ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ

theorem Fits.waste (f : Q.Fits L γ R r) (hl : 0 ≤ L) (P : Packing (Fin n) L L) :
    volume (frameHoles P.tile (Q.padded γ)) ≤ volume (Q.holes P) := by
  have eq : volume (Q.holes P) = volume (Q.outer ∩ gaps P.pinwheelCompletion) :=
    (measure_congr (Filter.EventuallyEqSet.rfl.inter
      (gaps_ae (P.pinwheelCompletion_disjoint hl hl)))).symm
  rw [eq]
  apply measure_mono
  intro z hz
  refine ⟨f.pad hz.1,?_⟩
  intro hit
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  rcases i with i|i
  · exact hz.2 (mem_iUnion.mpr ⟨i,hi⟩)
  exact disjoint_left.mp (i.1.openTile_disjoint_rect L L i.2) hi (f.board (f.pad hz.1))

theorem Fits.nonHigh (f : Q.Fits L γ R r) (P : Packing (Fin n) L L) (H : Finset (Fin n)) :
    volume.real (offHigh P.tile H (Q.middle γ)) ≤ volume.real (offHigh P.tile H Q.outer) :=
  measureReal_mono (sdiff_subset_sdiff_left f.sub) (measure_ne_top_of_subset sdiff_subset f.finite)

theorem Fits.restrict (f : Q.Fits L γ R r) (P : Packing (Fin n) L L) (w : ℂ) :
    (∫ z in Q.target, affineError P.tile (highFrame γ) w z) ≤
      ∫ z in Q.middle γ, affineError P.tile (highFrame γ) w z := by
  have int : IntegrableOn (affineError P.tile (highFrame γ) w) (Q.middle γ) := by
    apply (integrableOn_const (C := 1 + ‖w‖) (region_finite γ Q.a Q.b Q.l Q.u)).mono'
      (measurable_affineError P.disjoint _ _).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [affineError_eq,Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase])
  exact setIntegral_mono_set int (ae_of_all _ fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall f.inside)

theorem Fits.trivial (f : Q.Fits L γ R r) (P : Packing (Fin n) L L) :
    (∫ z in Q.target, affineError P.tile (highFrame γ) 1 z) ≤
      2 * ((Q.b - Q.a) * (Q.u - Q.l)) := by
  have hu : 0 ≤ Q.u - Q.l := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (show 0 ≤ halfHeight γ from abs_nonneg _)).trans f.tall
  apply (f.restrict P 1).trans
  apply le_trans (b := ∫ _z : Point in Q.middle γ, (2 : ℝ))
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrableOn_const (region_finite γ Q.a Q.b Q.l Q.u))
    exact ae_of_all _ fun z => by
      change affineError P.tile (highFrame γ) 1 z ≤ 2
      rw [affineError_eq]
      exact (norm_sub_le ..).trans (by rw [norm_rotatedPhase,norm_one]; norm_num)
  rw [setIntegral_const,smul_eq_mul,measureReal_def,middle,region_volume,← measureReal_def,
    rectangle_area (sub_nonneg.mp f.width.le) (sub_nonneg.mp hu),mul_comm]

end PhasePatch

end SquarePacking.WastedSpace.SharpWaste.Gap
