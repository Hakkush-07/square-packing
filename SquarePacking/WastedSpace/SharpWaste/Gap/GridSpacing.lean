module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridCover
import Mathlib.Tactic.Linarith

/-! # Separation at each abscissa from a single local timing test -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

variable {T y h B p z u t : ℝ} {U : Set ℝ}

/-- The time test gives a bound along the material trajectory.
At most a quarter of the time can come from the lateral displacement. -/
theorem spacing (pair : TransversePair F G) (test : FlightTest F G T y h A B p U z)
    (ht : t ∈ Icc r T) (near : |u - z| ≤ h)
    (cost : 2 * B + 2 * A ^ 2 * (|u - z| + 2 * B) ≤ |u - z| / 2) :
    |u - z| / 4 ≤ height G (G.label (z,y)) (G.label (u,y)) t := by
  let a := G.label (z,y)
  let b := G.label (u,y)
  let l := crossingLabel G F a t
  let d := leafTime F G b l - leafTime F G a l
  have init : leafX F G a l = t := pair.leaf_inverse a t
  have time : |d - (u - z)| ≤ |u - z| / 2 :=
    (test.2 u near l (show leafX F G a l ∈ Icc r T by rwa [init])).2.trans cost
  have lower : |u - z| / 2 ≤ |d| := by
    linarith [abs_sub_abs_le_abs_sub (u - z) d,abs_sub_comm (u - z) d]
  have move : |leafX F G b l - t| ≤ 1 / 2 * |d| := by
    have tr := travel F (by norm_num : (0 : ℝ) ≤ 1 / 2) pair.slow
      (leafTime F G a l) (leafTime F G b l) l
    rwa [pair.along,pair.along,init] at tr
  have change := travel G (by norm_num : (0 : ℝ) ≤ 1 / 2) pair.symm.slow t (leafX F G b l) b
  have upper : |d| ≤ |G.position (leafX F G b l) b - G.position t b| +
      height G a b t := by
    unfold d leafTime
    rw [init]
    exact abs_sub_le ..
  change _ ≤ height G a b t
  linarith only [upper,change,move,lower,abs_nonneg (u - z)]

theorem spaced (pair : TransversePair F G) (test : FlightTest F G T y h A B p U z)
    (ht : t ∈ Icc r T) {d : ℝ} (pd : 0 < d) (local' : d ≤ h)
    (cost : 2 * B + 2 * A ^ 2 * (d + 2 * B) ≤ d / 2) (far : d ≤ |u - z|) :
    d / 4 ≤ height G (G.label (z,y)) (G.label (u,y)) t := by
  have inc {a b : ℝ} (h : a ≤ b) :
      G.position t (G.label (a,y)) ≤ G.position t (G.label (b,y)) :=
    (G.strictMono_position t).monotone ((ordered_labels G y).monotone h)
  have small (v : ℝ) (eq : |v - z| = d) :
      d / 4 ≤ height G (G.label (z,y)) (G.label (v,y)) t := by
    rw [← eq] at local' cost ⊢
    exact spacing pair test ht local' cost
  unfold height
  rcases le_total z u with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at far
    have lo : z ≤ z + d := by linarith
    have hi : z + d ≤ u := by linarith
    have sub := small (z + d) (by rw [add_sub_cancel_left,abs_of_pos pd])
    unfold height at sub
    rw [abs_of_nonneg (sub_nonneg.mpr (inc lo))] at sub
    rw [abs_of_nonneg (sub_nonneg.mpr (inc le))]
    linarith only [sub,inc hi]
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at far
  have lo : z - d ≤ z := by linarith
  have hi : u ≤ z - d := by linarith
  have sub := small (z - d) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos pd])
  unfold height at sub
  rw [abs_of_nonpos (sub_nonpos.mpr (inc lo))] at sub
  rw [abs_of_nonpos (sub_nonpos.mpr (inc le))]
  linarith only [sub,inc hi]

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
