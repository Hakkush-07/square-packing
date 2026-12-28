module

public import SquarePacking.WastedSpace.ThreeAngles.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Nonoverlap for two successive tilted rows -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

namespace Layer

variable {F : Layout} (l : Layer F)

def start (i j : ℕ) := l.P + l.offset i + j * l.step

def row (i j : ℕ) : UnitSquare :=
  tileAt l.angle (l.start i j) (l.σ * l.start i j + i * l.pitch)

theorem row_coords {i j : ℕ} {z : Point} (h : z ∈ (l.row i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = l.start i j + u * l.C - v * l.P ∧
      z.2 = l.σ * l.start i j + i * l.pitch + u * l.P + v * l.C := by
  simpa only [angle,C,P,Frame.c,Frame.p,F.pos.cos_eq] using inside_tile h

theorem projections {i j : ℕ} {z : Point} (h : z ∈ (l.row i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      l.C * z.1 + l.P * z.2 =
        l.width * l.start i j + i * l.pitch * l.P + u ∧
      -l.P * z.1 + l.C * z.2 =
        i * l.pitch * l.C - l.C * l.shear * l.start i j + v := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := l.row_coords h
  refine ⟨u,v,hu,hU,hv,hV,?_,?_⟩ <;> rw [hx,hy]
  · unfold width
    linear_combination u * l.unit
  · unfold σ
    linear_combination l.start i j * l.sin_eq + v * l.unit

/-- The change of row offset is integral. If the horizontal displacement
is below one row step, only the fractional correction can be positive. -/
theorem short_shift {i j k r : ℕ} (ik : i ≤ k)
    (small : l.start k r - l.start i j < l.step) :
    l.start k r - l.start i j ≤ 2 * ((k : ℝ) - i) * F.pos.t := by
  have drop : l.offset k + r ≤ l.offset i + j := by
    by_contra! h
    have gap : (l.offset i : ℝ) + j + 1 ≤ l.offset k + (r : ℝ) := by
      exact_mod_cast (show l.offset i + j + 1 ≤ l.offset k + r by omega)
    have mono : l.offset i ≤ l.offset k := by
      unfold offset omitted
      split
      · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast ik) l.rate_pos.le)
      · exact le_rfl
    have nonneg := mul_nonneg (sub_nonneg.mpr
      (show (l.offset i : ℝ) ≤ l.offset k by exact_mod_cast mono)) (sub_nonneg.mpr l.step_le)
    unfold start at small
    linarith only [small, nonneg, mul_le_mul_of_nonneg_right gap l.step_pos.le]
  have h : (l.offset k : ℝ) + r ≤ l.offset i + (j : ℝ) := by exact_mod_cast drop
  have q : 1 - l.step ≤ F.pos.t := by
    have hc : F.pos.c ≤ l.C := le_rfl
    unfold Frame.c at hc
    linarith only [hc, l.step_lo]
  have g := mul_le_mul (l.offset_bound ik) q (sub_nonneg.mpr l.step_le)
    (by linarith [show (i : ℝ) ≤ k by exact_mod_cast ik])
  unfold start
  linarith only [g, mul_le_mul_of_nonneg_right h l.step_pos.le]

theorem row_separate {i j k r : ℕ} (ik : i < k) {z : Point}
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.row k r).openTile) : False := by
  obtain ⟨u,v,_,hU,_,hV,hx,hy⟩ := l.projections a
  obtain ⟨x,y,hx',_,hy',_,px,py⟩ := l.projections b
  have gap : (1 : ℝ) ≤ (k : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast ik
    linarith
  have pos : 0 ≤ (k : ℝ) - i := zero_le_one.trans gap
  have short : l.start k r - l.start i j < l.step := by
    by_contra! h
    have e := mul_le_mul_of_nonneg_left h (zero_le_one.trans l.width_lo)
    have p := mul_nonneg (mul_nonneg pos l.pitch_pos.le) l.pp.le
    linarith only [p, e, l.width_step, hx, px, hU, hx']
  have slip := mul_le_mul (l.short_shift ik.le short) l.shear_le l.shear_nn
    (mul_nonneg (mul_nonneg (by norm_num) pos) F.pos.ht.le)
  have slack := mul_nonneg (mul_nonneg pos (sq_nonneg F.pos.t)) l.cp.le
  have vstep := congrArg (fun x => ((k : ℝ) - i) * x) l.pitch_unit
  linarith only [hy, py, hV, hy', gap, slack, vstep, mul_le_mul_of_nonneg_right slip l.cp.le]

theorem row_unique {i j k r : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile)
    (b : z ∈ (l.row k r).openTile) : i = k ∧ j = r := by
  rcases lt_trichotomy i k with ik | rfl | ki
  · exact (l.row_separate ik a b).elim
  · obtain ⟨u,v,hu,hU,_,_,hx,_⟩ := l.projections a
    obtain ⟨x,y,hx',hX,_,_,px,_⟩ := l.projections b
    refine ⟨rfl, index_eq hu hU hx' hX ?_⟩
    unfold start at hx px
    linarith only [hx, px, congrArg (fun t => (j : ℝ) * t) l.width_step,
      congrArg (fun t => (r : ℝ) * t) l.width_step]
  · exact (l.row_separate ki b a).elim

end Layer

end SquarePacking.WastedSpace.ThreeAngles
