module

public import SquarePacking.Deficiency.ShortSlope.Section
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The transported short slope reads the upper row

Evaluate the slope at the actual upper end of each short slab, on
the same path as the lower weighted average. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

/-- The reference is a field on the section plane before selecting any slabs. -/
def field (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (χ w : ℝ → ℝ)
    (M : ℝ) (z : Point) :=
  slope w M (sectionTrace tile δ d χ z.1 z.2)

def along (Q : Tube tile δ) (χ : ℝ → ℝ) (t : ℝ) :=
  field tile δ Q.d χ Q.w Q.M (Q.F.position t Q.a, t)

open scoped NNReal in
theorem read_height
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {Q : Tube tile δ} (data : Q.Basic)
    {χ : ℝ → ℝ} (meas : Measurable χ) (range : ∀ x, χ x ∈ Icc 0 1)
    (full : ∀ z ∈ sweptRegion Q.F Q.a Q.b Q.l Q.r,
      χ ‖capField tile δ (Q.d.physical z)‖ = 1)
    {N R t B ρ h p : ℝ} {i j : ℤ} {f g : ℤ → ι}
    (W : Kernel Q.w Q.D Q.M Q.L N) (ratio : Q.D ≤ R * Q.M)
    (tiny : 2 * B ≤ 1 / 64) (ht : t + 1 / 8 ∈ Icc Q.l Q.r)
    (P : PairRows tile Q.d (Q.F.position t Q.a) Q.D t B ρ h p i j f g) :
    |Q.M * along Q χ (t + 1 / 8) -
      rise Q.w (Q.F.position t Q.a) h (level tile Q.d ∘ g) i j| ≤
        heightError Q.D Q.L N R B := by
  let u := Q.F.position (t + 1 / 8) Q.a
  have speed (z) := (Q.speed hd hp hs z).trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
  have close : |u - Q.F.position t Q.a| ≤ 1 := by
    have le := (Q.F.lipschitz_trajectory (L := 1) (by simpa using speed) Q.a).dist_le_mul
      (t + 1 / 8) t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at le
    exact le.trans (abs_le.mpr (by constructor <;> linarith))
  refine row_estimate P hd tiny close W (by linarith [data.wide]) ratio
    (physical_trace hd hp hs Q.d meas range u (t + 1 / 8)) (on_upper_chords P hd tiny close ?_)
  intro z hz
  apply full
  have room := data.room _ ht
  unfold Tube.width at room
  exact ⟨ht, by dsimp [u]; constructor <;> linarith [hz.1, hz.2]⟩

end SquarePacking.Deficiency.ShortSlope
