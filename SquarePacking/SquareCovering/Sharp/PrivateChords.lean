module

public import SquarePacking.SquareCovering.Sharp.CoverSlabs
public import SquarePacking.WastedSpace.SharpWaste.Charging.GridSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Private inner chords in a row of a covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z A B D M R : ℝ}
    {d : TransportDirection} {H w : ℝ → ℝ} {α : Type*} {S : Finset α} {I : α → BoardIndex n}
    {x : α → ℝ}

abbrev BoardPrice (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    (a b u ρ A : ℝ) (H : ℝ → ℝ) :=
  CoverPaid (transverse (complete t L) d 1) (level (complete t L) d)
    (fun i => (complete t L i).inclination) a b u ρ A H

/-- A larger trim than the tilt alone makes the chord private even
where two adjacent squares overlap. -/
def trimAt (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (H : ℝ → ℝ)
    (ρ : ℝ) (i : BoardIndex n) := 3 * fee H ρ (transverse (complete t L) d 1 i)

namespace BoardPrice

variable (P : BoardPrice t L d a b u ρ A H) {i : BoardIndex n}
include P

theorem trim (hx : transverse (complete t L) d 1 i ∈ Icc a b)
    (hy : |level (complete t L) d i - u| ≤ 1) :
    (complete t L i).inclination ≤ trimAt t L d H ρ i ∧ trimAt t L d H ρ i ≤ 1 / 64 := by
  unfold trimAt
  have h := P.angle i hx hy
  have f := P.cost.fee_small hx
  constructor
  · linarith [(complete t L i).inclination_nonneg]
  nlinarith [P.cost.narrow,P.cost.pos]

theorem unique {v y : ℝ} (hx : transverse (complete t L) d 1 i ∈ Icc a b)
    (hy : |level (complete t L) d i - u| ≤ 1)
    (hv : |v - transverse (complete t L) d 1 i| < 1 / 2 - trimAt t L d H ρ i)
    (fy : |y - level (complete t L) d i| ≤ 15 / 32) :
    ∀ j, d.physical (v,y) ∈ (complete t L j).closedTile → j = i := by
  intro j hit
  let X := transverse (complete t L) d 1
  let Y := level (complete t L) d
  let h := fee H ρ (X i)
  obtain ⟨G,p,hi,more⟩ := P.patches i hx hy
  change |v - X i| < 1 / 2 - 3 * h at hv
  change |y - Y i| ≤ _ at fy
  have nh : 0 ≤ h := p.nn
  have far := cover_extent (inclination_le_one _) hit
  simp only [transverse_center,level_center] at far
  have dx : |X j - X i| ≤ 2 :=
    (abs_sub_le _ v _).trans (by rw [abs_sub_comm _ v]; linarith [far.1])
  have dy : |Y j - Y i| ≤ 2 :=
    (abs_sub_le _ y _).trans (by rw [abs_sub_comm _ y]; linarith [far.2])
  have near := cover_extent (P.nearby i hx hy j dx dy) hit
  simp only [transverse_center,level_center] at near
  change |v - X j| ≤ 1 / 2 + h ∧ |y - Y j| ≤ 1 / 2 + h at near
  have sh : 256 * h ≤ ρ := p.small
  have ty : |Y j - Y i| ≤ 1 - ρ / 64 :=
    (abs_sub_le _ y _).trans (by rw [abs_sub_comm _ y]; linarith [near.2,p.sr])
  by_contra ne
  have sep := p.xsep hi (more j dx dy) (Ne.symm ne)
  simp only [sub_sub_sub_cancel_right] at sep
  have cmp : 1 - 2 * h ≤ |X j - X i| := sep ty
  exact cmp.not_gt ((abs_sub_le _ v _).trans_lt (by rw [abs_sub_comm _ v]; linarith [near.1]))

theorem private_point {v y : ℝ} (hx : transverse (complete t L) d 1 i ∈ Icc a b)
    (hy : |level (complete t L) d i - u| ≤ 1)
    (hv : |v - transverse (complete t L) d 1 i| ≤ 1 / 4)
    (fy : |y - level (complete t L) d i| ≤ 15 / 32) :
    ∀ j, d.physical (v,y) ∈ (complete t L j).closedTile → j = i :=
  P.unique hx hy (hv.trans_lt (by linarith [(P.trim hx hy).2])) fy

end BoardPrice

end SquarePacking.SquareCovering.Sharp
