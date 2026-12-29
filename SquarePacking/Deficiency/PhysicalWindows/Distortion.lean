module

public import SquarePacking.Deficiency.ShortSlope
public import SquarePacking.WastedSpace.SharpWaste.PathTilt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width and distortion of a material window

All estimates use the same integral of the physical hole density. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

def distortion (Q : Tube tile δ) :=
  windowCost Q.F Q.a Q.b Q.l Q.r (Q.d.sectionVelocity (capVelocity tile δ))

theorem distortion_le :
    ∃ C > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Q.a ≤ Q.b → Q.l ≤ Q.r →
      distortion Q ≤ C * Q.budget := by
  obtain ⟨C, pc, flow⟩ := packing_flow
  refine ⟨C, pc, ?_⟩
  intro ι tile δ Q hd hp hs ab lr
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs Q.d
  exact cost_from_density Q.F ab lr cv
    ((continuous_hole_charge _ 200).comp Q.d.physical.continuous) fun z _ =>
      (gv z).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) pc.le)

theorem width_error (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ab : Q.a ≤ Q.b) (anchor : Q.anchor ∈ Icc Q.l Q.r)
    {t : ℝ} (ht : t ∈ Icc Q.l Q.r) :
    |Q.width t - (Q.b - Q.a)| ≤ distortion Q := by
  obtain ⟨_, _, flow⟩ := packing_flow
  exact window_width Q.F (flow tile hd hp hs Q.d).1 ab anchor ht

theorem budget_nn (Q : Tube tile δ) (lr : Q.l ≤ Q.r) : 0 ≤ Q.budget :=
  swept_nonneg Q.F (fun _ => ENNReal.toReal_nonneg) _ _ lr

theorem room (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ab : Q.a ≤ Q.b) (anchor : Q.anchor ∈ Icc Q.l Q.r)
    (gap : Q.D + distortion Q ≤ Q.b - Q.a) : ∀ t ∈ Icc Q.l Q.r, Q.D ≤ Q.width t := by
  intro t ht
  linarith [(abs_le.mp (width_error hd hp hs ab anchor ht)).1]

theorem tilt_shift {x y u t : ℝ} (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (d : TransportDirection) (hx : u ≤ x) (hy : u ≤ y) :
    |anchorTilt tile δ d u x t - anchorTilt tile δ d u y t| ≤ |x - y| := by
  let f := fun z => ‖capField tile δ (d.physical (z, t))‖
  have cf : Continuous f := ((field_regular hd hp hs).1.comp
    (d.physical.continuous.comp (continuous_id'.prodMk continuous_const))).norm
  have small (z) (_ : z ∈ Set.uIoc y x) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact ((field_regular hd hp hs).2.2 _).1.trans (by linarith [Real.pi_le_four])
  unfold anchorTilt
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_of_le hy]
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable (μ := volume) u y) (cf.intervalIntegrable y x)
  change |(∫ z in u..x, f z) - ∫ z in u..y, f z| ≤ _
  rw [← eq, add_sub_cancel_left, ← Real.norm_eq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const small

end SquarePacking.Deficiency.PhysicalWindows
