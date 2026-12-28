module

public import SquarePacking.WastedSpace.FourAngles.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Separation of tilted tiles across a reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Reset

variable {f : Frame} (l : Reset f)


theorem coords {i j : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = l.X₀ i j + u*f.c - v*f.p ∧
      z.2 = l.g.F (l.X₀ i j) + i*l.pitch + u*f.p + v*f.c := by
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := inside_tile a
  rw [show Real.cos f.γ = f.c from f.cos_eq] at x y
  exact ⟨u,v,hu,hU,hv,hV,x,y⟩

theorem axes {i j : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      f.c*z.1 + f.p*z.2 = l.g.Q (l.X₀ i j) + i*l.pitch*f.p + u ∧
      z.2 - f.s*z.1 = i*l.pitch - l.g.V (l.X₀ i j) + v*f.a := by
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := l.coords a
  refine ⟨u,v,hu,hU,hv,hV,?_,?_⟩ <;> rw [x,y]
  · unfold Profile.Q
    linear_combination u * f.unit
  · unfold Profile.F
    linear_combination -u * f.cs + v * f.slope

theorem shift {i k : ℕ} (ik : i ≤ k) :
    let e := l.g.Q (l.u.L k + f.p) - l.g.Q (l.u.L i + f.p) -
      ((l.u.L k : ℝ) - l.u.L i)
    0 - f.t * ((k : ℝ)-i) ≤ e ∧ e ≤ 2*f.t*((k : ℝ)-i) := by
  obtain ⟨a,b⟩ := l.u.L_shift ik
  obtain ⟨c,d⟩ := l.g.Q_bounds (add_le_add_left a f.p)
  have hi : f.a ≤ 1 + 2*f.t := by linarith [f.ahi,Layer.t_sq f,f.ht]
  unfold Frame.c at c
  dsimp
  constructor <;> linarith only [c,d,mul_le_mul_of_nonneg_left b f.ht.le,
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr a)]

theorem row_sep {i j k r : ℕ} {z : Point} (hj : j < f.m) (hr : r < f.m)
    (ji : i < l.u.I j) (rk : k < l.u.I r) (ik : i < k)
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.row k r).openTile) : False := by
  obtain ⟨u,v,_,hU,_,hV,x,y⟩ := l.axes a
  obtain ⟨p,q,hp,_,hq,_,s,t⟩ := l.axes b
  have gap : (i : ℝ) + 1 ≤ k := by exact_mod_cast ik
  have kn : 0 ≤ (k : ℝ) - i := by linarith
  obtain ⟨lo,hi⟩ := l.shift ik.le
  have m : r ≤ j := by
    by_contra! g
    have d : (j : ℝ)+1 ≤ r := by exact_mod_cast g
    have e : f.t ≤ l.pitch * f.p := by
      linarith only [mul_le_mul_of_nonneg_right l.pitch_lo f.pnn,f.t_le,f.ht]
    linarith only [x,s,hp,hU,d,lo,l.origin hj ji,l.origin hr rk,
      mul_le_mul_of_nonneg_right e kn]
  have qdiff : l.g.Q (l.X₀ k r) - l.g.Q (l.X₀ i j) ≤ 2*f.t*((k : ℝ)-i) := by
    linarith only [hi,l.origin hj ji,l.origin hr rk,show (r : ℝ) ≤ j by exact_mod_cast m]
  have vd : l.g.V (l.X₀ k r) - l.g.V (l.X₀ i j) ≤ 10*f.t*f.p*((k : ℝ)-i) := by
    have nn := mul_nonneg f.ht.le kn
    rcases le_total (l.X₀ k r) (l.X₀ i j) with h | h
    · linarith only [l.g.mono h,mul_nonneg nn f.pnn]
    have c : 1/2 ≤ f.c := by unfold Frame.c; linarith [f.small]
    have d : l.X₀ k r - l.X₀ i j ≤ 10*f.t*((k : ℝ)-i) := by
      linarith only [qdiff,(l.g.Q_bounds h).1,nn,
        mul_le_mul_of_nonneg_right c (sub_nonneg.mpr h)]
    linarith only [(l.g.diff h).2,mul_le_mul_of_nonneg_left d f.pnn]
  unfold pitch at y t
  linarith only [y,t,vd,mul_lt_mul_of_pos_right hV f.ap,mul_pos hq f.ap,
    mul_le_mul_of_nonneg_right gap f.ap.le]

theorem row_unique {i j k r : ℕ} {z : Point} (hj : j < f.m) (hr : r < f.m)
    (ji : i < l.u.I j) (rk : k < l.u.I r)
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.row k r).openTile) : i = k ∧ j = r := by
  rcases lt_trichotomy i k with h | rfl | h
  · exact (l.row_sep hj hr ji rk h a b).elim
  · obtain ⟨u,v,hu,hU,_,_,x,_⟩ := l.axes a
    obtain ⟨p,q,hp,hP,_,_,s,_⟩ := l.axes b
    exact ⟨rfl,index_eq hu hU hp hP (by linarith only [x,s,l.origin hj ji,l.origin hr rk])⟩
  · exact (l.row_sep hr hj rk ji h b a).elim

end Reset

end SquarePacking.WastedSpace.FourAngles
