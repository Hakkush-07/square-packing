module

public import SquarePacking.Deficiency.ShortSlope.Mean
public import SquarePacking.Deficiency.MovingWindows.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating over the actual upper chords

A chord's contribution to the error may have a term proportional to
its inclination and a uniform term. Only the latter is multiplied by
the number of columns. The holes are paid for by the same tilt sum. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection}
    {a D t B ρ h p u : ℝ} {i j : ℤ} {f g : ℤ → ι}
    {w : ℝ → ℝ} {M L N R : ℝ} {Z : ℝ → ℂ}

/-- On the inner chord compare the trace with the phase at the
individual upper center. No condition on its value in the gaps. -/
def OnRow (tile : ι → UnitSquare) (d : TransportDirection) (g : ℤ → ι)
    (i j : ℤ) (u : ℝ) (Z : ℝ → ℂ) : Prop :=
  ∀ k ∈ Finset.Icc i j, ∀ z ∈ coreChord tile d (g k) u,
    ‖Z z - gridPhase (level tile d (g k) - 1 / 2)‖ ≤ 8 * (tile (g k)).inclination

variable (P : PairRows tile d a D t B ρ h p i j f g)
include P

theorem displacement {k : ℤ} (hk : k ∈ Finset.Icc i j) :
    |level tile d (g k) - (t + 1 / 2)| ≤ B :=
  (P.high _ (Finset.Icc_subset_Icc (by omega) le_rfl hk)).2

theorem sample_near (hu : |u - a| ≤ 1) {k : ℤ} (hk : k ∈ Finset.Icc i j)
    {z : ℝ} (hz : z ∈ coreChord tile d (g k) u) : |z - (h + k - a)| ≤ 3 := by
  apply abs_le.mpr
  constructor <;> linarith only [hz.1, hz.2, (tile (g k)).inclination_nonneg,
    abs_le.mp (P.upper.sample k hk), abs_le.mp hu]

theorem quadrature (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (tiny : 2 * B ≤ 1 / 64) (hu : |u - a| ≤ 1)
    {F : ℝ → ℝ} {v : ℤ → ℝ} {C A H : ℝ}
    (ig : Integrable F) (supp : ∀ z ∉ Icc 10 (D - 10), F z = 0)
    (nc : 0 ≤ C) (na : 0 ≤ A) (nh : 0 ≤ H)
    (bd : ∀ z, |F z| ≤ C) (small : ∀ k ∈ Finset.Icc i j, |v k| ≤ C)
    (err : ∀ k ∈ Finset.Icc i j, ∀ z ∈ coreChord tile d (g k) u,
      |F z - v k| ≤ A * (tile (g k)).inclination + H) :
    |(∫ z, F z) - ∑ k ∈ Finset.Icc i j, v k| ≤ D * H + (2 * A + 12 * C) * B := by
  obtain ⟨l, r, sub, cores⟩ := P.upper.cores hd tiny hu
  apply (cores.compare ig (fun z hz => supp z (mt (@sub z) hz)) nc bd small
    (e := fun k => A * (tile (g k)).inclination + H)
    (fun k _ => add_nonneg (mul_nonneg na (tile (g k)).inclination_nonneg) nh) err).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left P.upper.total na,
    mul_le_mul_of_nonneg_left P.upper.total nc, mul_le_mul_of_nonneg_right P.band.count nh]

end SquarePacking.Deficiency.ShortSlope
