module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafCoordinates
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Travel time between sampled leaves in either direction -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {ι : Type} {tile : ι → UnitSquare} {δ T y h H B z u : ℝ}
    {d : TransportDirection} {D : ℝ → ℝ}

private theorem travel_le {A : ℝ} (pa : 0 ≤ A) (slow : ∀ z, |v z| ≤ A)
    (F : TransverseFlow v s) (a b l : ℝ) :
    |F.position b l - F.position a l| ≤ A * |b - a| := by
  have vel := (F.lipschitz_trajectory (L := ⟨A,pa⟩)
    (fun p => (Real.norm_eq_abs _).trans_le (slow p)) l).dist_le_mul b a
  rw [Real.dist_eq,Real.dist_eq] at vel
  exact vel

/-- The end point can lie outside the observation region. Spacing
is needed at the initial abscissa alone. -/
theorem TransversePair.flight (pair : TransversePair F G)
    (budget : EntryBudget tile δ d G T D) (hy : y ∈ Icc r T)
    (ph : 0 < h) (small : B ≤ h) (good : Safe G D y h H B z) (near : |u - z| ≤ h)
    {A : ℝ} (pa : 0 ≤ A) (slow : ∀ p, |v p| ≤ A)
    {l : ℝ} (start : leafX F G (G.label (z, y)) l ∈ Icc r T) :
    let a := leafTime F G (G.label (z, y)) l
    let b := leafTime F G (G.label (u, y)) l
    |b - a - (u - z)| ≤ 2 * B + A ^ 2 * |b - a| := by
  intro a b
  let X := leafX F G (G.label (z, y)) l
  let Y := leafX F G (G.label (u, y)) l
  let c := G.label (u, y)
  have dist : |Y - X| ≤ A * |b - a| := by
    unfold X Y
    rw [← pair.along,← pair.along]
    exact travel_le pa slow F _ _ _
  have gw : ∀ q, |w q| ≤ A := fun q => by simpa only [pair.normal,abs_neg] using slow q.swap
  have vert : |b - G.position X c| ≤ A ^ 2 * |b - a| :=
    (travel_le pa gw G X Y c).trans ((mul_le_mul_of_nonneg_left dist pa).trans_eq (by ring))
  have level : |G.position X c - a - (u - z)| ≤ 2 * B :=
    entry_spacing budget pair.other hy ph small good near _ start
  rw [abs_le] at vert level ⊢
  constructor <;> linarith

theorem flight_bounds {a d A : ℝ} (slow : A ^ 2 ≤ 1 / 2)
    (flight : |a - d| ≤ 2 * B + A ^ 2 * |a|) :
    |a| ≤ 2 * (|d| + 2 * B) ∧ |a - d| ≤ 2 * B + 2 * A ^ 2 * (|d| + 2 * B) := by
  have dur : |a| ≤ 2 * (|d| + 2 * B) := by
    linarith [abs_sub_abs_le_abs_sub a d,mul_le_mul_of_nonneg_right slow (abs_nonneg a)]
  exact ⟨dur,flight.trans (by linarith [mul_le_mul_of_nonneg_left dur (sq_nonneg A)])⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
