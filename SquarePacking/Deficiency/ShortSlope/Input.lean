module

public import SquarePacking.Deficiency.MovingWindows
public import SquarePacking.Deficiency.ShortSlope.Read
public import SquarePacking.Deficiency.ShortSlope.Tolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the height estimate to the short input

Both guard strips are fixed before any contacts are selected. The same
phase trace therefore works for every allowed adjustment of the ends. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ K J ρ η κ N R u v : ℝ}
    {Q : Tube tile δ} {χ : ℝ → ℝ}

theorem from_cost (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (data : Small Q ρ η K J)
    (W : Kernel Q.w Q.D Q.M Q.L N) (ratio : Q.D ≤ R * Q.M)
    (meas : Measurable χ) (range : ∀ x, χ x ∈ Icc 0 1)
    (full : ∀ z ∈ sweptRegion Q.F Q.a Q.b Q.l Q.r,
      χ ‖capField tile δ (Q.d.physical z)‖ = 1)
    (left : Q.l + 2 ≤ u) (order : u ≤ v) (right : v ≤ Q.r - 3)
    (cost : let B := rowError (Q.tilt K) ρ
      2 * B ≤ 1 / 64 ∧
        4 * (12 * Q.L * B + 32 * B ^ 2 + 2 * heightError Q.D Q.L N R B) +
          2 * endpointError B Q.L δ ≤ κ * (ρ * Q.floor / 4)) :
    ShortInput Q K J ρ η κ u v (along Q χ) := by
  refine ⟨data, left, order, right, ?_⟩
  intro t ht
  have inside : t + 1 / 8 ∈ Icc Q.l Q.r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨_, cost.2, fun P =>
    read_height hd hp hs data.toBasic meas range full W ratio cost.1 inside P⟩

theorem tilt_le {C : ℝ} (data : Q.Basic) (le : J ≤ C) : Q.tilt J ≤ Q.tilt C :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right le data.budget_nn)

end SquarePacking.Deficiency.ShortSlope
