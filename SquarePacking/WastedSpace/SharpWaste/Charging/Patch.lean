module

public import SquarePacking.WastedSpace.SharpWaste.Box
public import SquarePacking.Transport.SectionGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite test for nearly upright contacts

In a box with uncovered area at most h, every rectangle of area
greater than h contains a covered point. Allowing for the tilt
turns this into two inequalities on the centers.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

/-- X and Y are coordinates relative to the patch center. Only
tiles with sufficiently small inclination are marked good. -/
structure Patch {ι : Type*} (X Y : ι → ℝ) (good : ι → Prop) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  sep : ∀ {i j}, good i → good j → i ≠ j →
    1 - 2 * h ≤ |X j - X i| ∨ 1 - 2 * h ≤ |Y j - Y i|
  fill : ∀ a b c d : ℝ, -3 ≤ a → a < b → b ≤ 3 → -3 ≤ c → c < d → d ≤ 3 →
    h < (b - a) * (d - c) → ∃ i, good i ∧
      X i ∈ Ioo (a - 1 / 2 - h) (b + 1 / 2 + h) ∧
      Y i ∈ Ioo (c - 1 / 2 - h) (d + 1 / 2 + h)

variable {ι : Type*} {h : ℝ} {q : UnitSquare} {p : Point}

theorem tile_extent (tilt : q.inclination ≤ h) (hp : p ∈ q.closedTile) :
    |p.1 - q.center.1| ≤ 1 / 2 + h ∧ |p.2 - q.center.2| ≤ 1 / 2 + h := by
  rw [← q.closedTile_canonical] at hp
  let a := q.canonical
  let u := (a.coord p).1
  let v := (a.coord p).2
  have x : |u| ≤ 1 / 2 := abs_le.mpr hp.1
  have y : |v| ≤ 1 / 2 := abs_le.mpr hp.2
  have b : |Real.sin a.angle| ≤ h :=
    Real.abs_sin_le_abs.trans (q.abs_signedAngle.trans_le tilt)
  have n := (abs_nonneg _).trans b
  have coord : a.verticalLine u v = p := a.verticalLine_coord p
  rw [← coord]
  change |q.center.1 + u * Real.cos a.angle - v * Real.sin a.angle - q.center.1| ≤ _ ∧
    |q.center.2 + u * Real.sin a.angle + v * Real.cos a.angle - q.center.2| ≤ _
  rw [show q.center.1 + u * Real.cos a.angle - v * Real.sin a.angle - q.center.1 =
      u * Real.cos a.angle - v * Real.sin a.angle by ring,
    show q.center.2 + u * Real.sin a.angle + v * Real.cos a.angle - q.center.2 =
      u * Real.sin a.angle + v * Real.cos a.angle by ring]
  constructor
  · apply (abs_sub ..).trans
    rw [abs_mul, abs_mul]
    linarith only [n, mul_le_mul x (Real.abs_cos_le_one a.angle) (abs_nonneg _) (by norm_num),
      mul_le_mul y b (abs_nonneg _) (by norm_num)]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  linarith only [n, mul_le_mul y (Real.abs_cos_le_one a.angle) (abs_nonneg _) (by norm_num),
    mul_le_mul x b (abs_nonneg _) (by norm_num)]

theorem tile_core (tilt : q.inclination ≤ h)
    (hx : |p.1 - q.center.1| < 1 / 2 - h) (hy : |p.2 - q.center.2| < 1 / 2 - h) :
    p ∈ q.openTile := by
  let a := q.canonical
  have b : |Real.sin a.angle| ≤ h :=
    Real.abs_sin_le_abs.trans (q.abs_signedAngle.trans_le tilt)
  have n := (abs_nonneg _).trans b
  have est {x : ℝ} (l : |x| < 1 / 2 - h) :
      |x * Real.cos a.angle| < 1 / 2 - h ∧ |x * Real.sin a.angle| ≤ h := by
    rw [abs_mul, abs_mul]
    exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt l,
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith : |x| ≤ 1)).trans b⟩
  rw [← q.openTile_canonical]
  apply And.intro
  · apply abs_lt.mp
    apply (abs_add_le ..).trans_lt
    exact (add_lt_add_of_lt_of_le (est hx).1 (est hy).2).trans_eq (by ring)
  apply abs_lt.mp
  apply (abs_add_le ..).trans_lt
  rw [neg_mul, abs_neg]
  exact (add_lt_add_of_le_of_lt (est hx).2 (est hy).1).trans_eq (by ring)

theorem tile_separation {a b : UnitSquare} (ha : a.inclination ≤ h) (hb : b.inclination ≤ h)
    (dis : Disjoint a.openTile b.openTile) :
    1 - 2 * h ≤ |b.center.1 - a.center.1| ∨ 1 - 2 * h ≤ |b.center.2 - a.center.2| := by
  by_contra! l
  obtain ⟨x, y⟩ := l
  let z : Point := ((a.center.1 + b.center.1) / 2, (a.center.2 + b.center.2) / 2)
  have x' := abs_lt.mp x
  have y' := abs_lt.mp y
  refine disjoint_left.mp dis (tile_core (p := z) ha ?_ ?_) (tile_core hb ?_ ?_) <;>
    apply abs_lt.mpr <;> dsimp [z] <;> constructor <;> linarith

end SquarePacking.WastedSpace.SharpWaste.Charging
