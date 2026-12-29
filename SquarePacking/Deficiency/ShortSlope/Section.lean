module

public import SquarePacking.Deficiency.ShortSlope.Estimate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical trace on an upper row

Use the section coordinates for both directions and the ordinary
background phase in the gaps. The cutoff is applied to the norm of
the smoothed field in physical coordinates. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection} {δ : ℝ}
    {χ : ℝ → ℝ} {a D t B ρ h p u : ℝ} {i j : ℤ} {f g : ℤ → ι}

def sectionTrace (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (χ : ℝ → ℝ) (u y : ℝ) (z : ℝ) :=
  (χ ‖capField tile δ (d.physical (u + z, y))‖ : ℂ) * phaseSection tile d y (u + z)

theorem physical_trace
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection)
    (meas : Measurable χ) (range : ∀ x, χ x ∈ Icc 0 1) (u y : ℝ) :
    Trace (sectionTrace tile δ d χ u y) := by
  have path : Continuous (fun z => d.physical (u + z, y)) :=
    d.physical.continuous.comp ((continuous_const.add continuous_id').prodMk continuous_const)
  have c := ((field_regular hd hp hs).1.comp path).norm
  refine ⟨(Complex.measurable_ofReal.comp (meas.comp c.measurable)).mul
    ((measurable_phaseSection hd d y).comp (measurable_const.add measurable_id')), ?_⟩
  intro z
  rw [sectionTrace, norm_mul, norm_phaseSection, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (range _).1]
  exact (range _).2

theorem on_upper_chords (P : PairRows tile d a D t B ρ h p i j f g)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (tiny : 2 * B ≤ 1 / 64) (hu : |u - a| ≤ 1)
    (full : ∀ z ∈ Icc 0 D, χ ‖capField tile δ (d.physical (u + z, t + 1 / 8))‖ = 1) :
    OnRow tile d g i j u (sectionTrace tile δ d χ u (t + 1 / 8)) := by
  intro k hk z hz
  have inside : z ∈ Icc 0 D := by
    have b := P.band.bounds hk
    constructor <;> linarith only [abs_le.mp (sample_near P hu hk hz), b.1, b.2]
  have mem : (u + z, t + 1 / 8) ∈ (d.sectionTile (tile (g k))).openTile := by
    rw [TransportDirection.openTile_sectionTile]
    exact P.upper.inside tiny (abs_le.mpr (by constructor <;> linarith)) k hk z hz
  have eq : phaseSection tile d (t + 1 / 8) (u + z) =
      (d.sectionTile (tile (g k))).verticalPhase (u + z, t + 1 / 8) :=
    axialPhase_interior (sections_disjoint hd d) (i := g k) mem
  rw [sectionTrace, full z inside, Complex.ofReal_one, one_mul, eq, ← level_center]
  apply (verticalPhase_center_le _ mem).trans
  rw [TransportDirection.abs_sectionTile_angle]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four])
    (tile (g k)).inclination_nonneg

end SquarePacking.Deficiency.ShortSlope
