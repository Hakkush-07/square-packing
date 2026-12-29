module

public import SquarePacking.Deficiency.PhysicalWindows.Material
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The translated tilt penalty

Take the mean norm of the same smoothed field used in the short
slope. The time evolution and the discrepancy between the material
and translated right edges are both paid from the swept budget. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

def translated (Q : Tube tile δ) (t : ℝ) :=
  anchorTilt tile δ Q.d (Q.F.position t Q.a) (Q.F.position t Q.a + (Q.b - Q.a)) t

def penalty (Q : Tube tile δ) (M t : ℝ) := translated Q t / ((Q.b - Q.a) * M)

theorem translated_nn (Q : Tube tile δ) (t : ℝ) : 0 ≤ translated Q t :=
  integral_nonneg fun _ => norm_nonneg _

theorem translated_anchor (Q : Tube tile δ) :
    translated Q Q.anchor = anchorTilt tile δ Q.d Q.a Q.b Q.anchor := by
  unfold translated
  rw [Q.F.initial, add_sub_cancel]

theorem translated_change :
    ∃ C > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Q.a ≤ Q.b → Q.l + 1 ≤ Q.r → Q.anchor ∈ Icc Q.l Q.r →
      ∀ t ∈ Icc Q.l Q.r, |translated Q t - translated Q Q.anchor| ≤ C * Q.budget := by
  obtain ⟨A, pa, change⟩ := mass_change
  obtain ⟨J, pj, cost⟩ := distortion_le
  refine ⟨J + A, by positivity, ?_⟩
  intro ι tile δ Q hd hp hs ab time anchor t ht
  have len := width_error hd hp hs ab anchor ht
  have right := tilt_shift hd hp hs Q.d (t := t)
    ((Q.F.strictMono_position t).monotone ab)
    (le_add_of_nonneg_right (sub_nonneg.mpr ab))
  have h : |translated Q t - massAt Q t| ≤ distortion Q := by
    rw [abs_sub_comm]
    apply right.trans
    rwa [show Q.F.position t Q.b - (Q.F.position t Q.a + (Q.b - Q.a)) =
      Q.width t - (Q.b - Q.a) by unfold Tube.width; ring]
  rw [translated_anchor, add_mul]
  exact (abs_sub_le _ (massAt Q t) _).trans
    (add_le_add (h.trans (cost Q hd hp hs ab (anchor.1.trans anchor.2)))
      (change Q hd hp hs time anchor t ht))

def value (Q : Tube tile δ) (s : ℝ → ℝ) (M cap t : ℝ) :=
  potential cap (Q.floor / Q.M) (Q.mean t) (s t) (penalty Q M t)

theorem tilt_of_change (Q : Tube tile δ) {s : ℝ → ℝ} {cap M C : ℝ}
    (m : 0 < M) (ab : Q.a < Q.b) (floor : 0 ≤ Q.floor / Q.M)
    (start : Q.anchor = Q.l)
    (bound : |translated Q Q.r - translated Q Q.anchor| ≤ C * Q.budget)
    (nz : value Q s M cap Q.r ≠ value Q s M cap Q.l) :
    anchorTilt tile δ Q.d Q.a Q.b Q.anchor ≤ cap * ((Q.b - Q.a) * M) + C * Q.budget := by
  have pos := mul_pos (sub_pos.mpr ab) m
  have low (t) (h : value Q s M cap t ≠ 0) : translated Q t ≤ cap * ((Q.b - Q.a) * M) := by
    apply (div_le_iff₀ pos).mp
    change penalty Q M t ≤ cap
    by_contra! large
    apply h
    unfold value potential
    have nn : 0 ≤ cut (Q.floor / Q.M) |Q.mean t - s t| := le_max_right ..
    exact max_eq_right (by linarith [min_le_right |s t| cap])
  rw [← translated_anchor]
  by_cases h : value Q s M cap Q.r = 0
  · have u := low Q.l (fun e => nz (h.trans e.symm))
    have nn := (abs_nonneg _).trans bound
    rw [← start] at u
    exact u.trans (le_add_of_nonneg_right nn)
  linarith [low _ h, (abs_le.mp bound).1]

end SquarePacking.Deficiency.PhysicalWindows
