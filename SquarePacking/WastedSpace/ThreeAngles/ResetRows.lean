module

public import SquarePacking.WastedSpace.ThreeAngles.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Projection and separation on the resampled reset rows -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (xi)

open FourAngles (Profile resetWidth xi_pos)

structure Reset (F : Layout) where
  g : Profile F.pos
  u : Pulse F
  W : ℝ
  b : ℕ
  wide : W ∈ band F (resetWidth F.pos)
  size : (b : ℝ) ∈ Icc ((F.pos.m : ℝ)/2) (2 * F.pos.m)

namespace Reset

variable {F : Layout} (l : Reset F)

theorem width_range : l.W ∈ Icc ((F.pos.m : ℝ) - 1) (F.pos.m : ℝ) := by
  obtain ⟨a,b⟩ := l.wide
  unfold resetWidth at a b
  constructor <;> linarith only [a,b,F.scale.xs,xi_pos F.pos,F.small]

def pitch (_l : Reset F) := F.pos.a + 10 * F.pos.t * F.pos.p
def X₀ (i j : ℕ) :=
  Classical.choose (l.g.solve (l.u.L i + F.pos.p) (max 0 ((j : ℝ) - l.u.L i)) (le_max_left ..))

def row (i j : ℕ) :=
  tileAt F.pos.γ (l.X₀ i j) (l.g.F (l.X₀ i j) + i * l.pitch)

theorem pitch_lo : 1 ≤ l.pitch := by
  unfold pitch
  linarith only [F.pos.alo,F.pos.ht,mul_nonneg F.pos.ht.le F.pos.pnn]

theorem pitch_hi : l.pitch ≤ 1 + F.pos.t + 11 * F.pos.t * F.pos.p := by
  unfold pitch
  linarith only [F.pos.ahi,mul_le_mul_of_nonneg_left F.pos.t_le F.pos.ht.le,sq_nonneg F.pos.t]

theorem origin {i j : ℕ} (hj : j < F.pos.m) (a : i < l.u.I j) :
    l.g.Q (l.X₀ i j) = l.g.Q (l.u.L i + F.pos.p) + ((j : ℝ) - l.u.L i) := by
  have e := Classical.choose_spec (l.g.solve (l.u.L i + F.pos.p)
    (max 0 ((j : ℝ) - l.u.L i)) (le_max_left ..))
  unfold X₀
  exact e.trans (by rw [max_eq_right (sub_nonneg.mpr (l.u.active_slot hj a).1)])

theorem start_bounds {i j : ℕ} (hj : j < F.pos.m) (a : i < l.u.I j) :
    l.u.L i + F.pos.p ≤ l.X₀ i j ∧
    l.X₀ i j ≤ l.u.L i + F.pos.p + F.pos.c * ((j : ℝ) - l.u.L i) + 4 * xi F.pos ∧
    (j : ℝ) - 1 ≤ l.X₀ i j := by
  have eq := l.origin hj a
  have lo : l.u.L i + F.pos.p ≤ l.X₀ i j := by
    apply l.g.Q_mono.le_iff_le.mp
    linarith only [eq,(l.u.active_slot hj a).1]
  rw [l.g.project,l.g.project] at eq
  have w := congrArg (fun z => F.pos.c * z) eq
  have v := congrArg (fun z => (l.X₀ i j - (l.u.L i + F.pos.p)) * z) F.pos.ca
  have p : 0 ≤ l.g.V (l.u.L i + F.pos.p) := by
    rw [← l.g.zero]
    exact l.g.mono (by linarith [F.pos.pp, Nat.cast_nonneg (α := ℝ) (l.u.L i)])
  have x := mul_le_mul_of_nonneg_left (l.g.size (l.X₀ i j)) F.pos.cpos.le
  refine ⟨lo, ?_, ?_⟩
  · linarith only [w,v,x,mul_le_of_le_one_left (xi_pos F.pos).le F.pos.cle,
      mul_nonneg F.pos.cpos.le (mul_nonneg F.pos.pnn p)]
  · have g := mul_le_mul_of_nonneg_left (l.g.mono lo) (mul_nonneg F.pos.cpos.le F.pos.pnn)
    have r : F.pos.t * j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) F.pos.ht.le).trans_eq F.scale.tm
    have low : (j : ℝ) - 1 ≤ l.u.L i + F.pos.p + F.pos.c * ((j : ℝ) - l.u.L i) := by
      unfold Frame.c
      linarith only [r,F.pos.pp,mul_nonneg F.pos.ht.le (Nat.cast_nonneg (α := ℝ) (l.u.L i))]
    linarith only [w,v,g,low]

end Reset

namespace Reset

variable {F : Layout} (l : Reset F)


theorem coords {i j : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = l.X₀ i j + u*F.pos.c - v*F.pos.p ∧
      z.2 = l.g.F (l.X₀ i j) + i*l.pitch + u*F.pos.p + v*F.pos.c := by
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := inside_tile a
  rw [show Real.cos F.pos.γ = F.pos.c from F.pos.cos_eq] at x y
  exact ⟨u,v,hu,hU,hv,hV,x,y⟩

theorem axes {i j : ℕ} {z : Point} (a : z ∈ (l.row i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      F.pos.c*z.1 + F.pos.p*z.2 = l.g.Q (l.X₀ i j) + i*l.pitch*F.pos.p + u ∧
      z.2 - F.pos.s*z.1 = i*l.pitch - l.g.V (l.X₀ i j) + v*F.pos.a := by
  obtain ⟨u,v,hu,hU,hv,hV,x,y⟩ := l.coords a
  refine ⟨u,v,hu,hU,hv,hV,?_,?_⟩ <;> rw [x,y]
  · unfold Profile.Q
    linear_combination u * F.pos.unit
  · unfold Profile.F
    linear_combination -u * F.pos.cs + v * F.pos.slope

theorem shift {i k : ℕ} (ik : i ≤ k) :
    let e := l.g.Q (l.u.L k + F.pos.p) - l.g.Q (l.u.L i + F.pos.p) -
      ((l.u.L k : ℝ) - l.u.L i)
    0 - 2*F.pos.t * ((k : ℝ)-i) ≤ e ∧ e ≤ 4*F.pos.t*((k : ℝ)-i) := by
  obtain ⟨a,b⟩ := l.u.L_shift ik
  obtain ⟨c,d⟩ := l.g.Q_bounds (add_le_add_left a F.pos.p)
  have hi : F.pos.a ≤ 1 + 2*F.pos.t := by linarith [F.pos.ahi,FourAngles.Layer.t_sq F.pos,F.pos.ht]
  unfold Frame.c at c
  dsimp
  constructor <;> linarith only [c,d,mul_le_mul_of_nonneg_left b F.pos.ht.le,
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr a)]

theorem row_sep {i j k r : ℕ} {z : Point} (hj : j < F.pos.m) (hr : r < F.pos.m)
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
    have e : 2*F.pos.t ≤ l.pitch * F.pos.p := by
      linarith only [mul_le_mul_of_nonneg_right l.pitch_lo F.pos.pnn,F.pos.t_le,F.pos.ht]
    linarith only [x,s,hp,hU,d,lo,l.origin hj ji,l.origin hr rk,
      mul_le_mul_of_nonneg_right e kn]
  have qdiff : l.g.Q (l.X₀ k r) - l.g.Q (l.X₀ i j) ≤ 4*F.pos.t*((k : ℝ)-i) := by
    linarith only [hi,l.origin hj ji,l.origin hr rk,show (r : ℝ) ≤ j by exact_mod_cast m]
  have vd : l.g.V (l.X₀ k r) - l.g.V (l.X₀ i j) ≤ 10*F.pos.t*F.pos.p*((k : ℝ)-i) := by
    have nn := mul_nonneg F.pos.ht.le kn
    rcases le_total (l.X₀ k r) (l.X₀ i j) with h | h
    · linarith only [l.g.mono h,mul_nonneg nn F.pos.pnn]
    have c : 1/2 ≤ F.pos.c := by unfold Frame.c; linarith [F.pos.small]
    have d : l.X₀ k r - l.X₀ i j ≤ 10*F.pos.t*((k : ℝ)-i) := by
      linarith only [qdiff,(l.g.Q_bounds h).1,nn,
        mul_le_mul_of_nonneg_right c (sub_nonneg.mpr h)]
    linarith only [(l.g.diff h).2,mul_le_mul_of_nonneg_left d F.pos.pnn]
  unfold pitch at y t
  linarith only [y,t,vd,mul_lt_mul_of_pos_right hV F.pos.ap,mul_pos hq F.pos.ap,
    mul_le_mul_of_nonneg_right gap F.pos.ap.le]

theorem row_unique {i j k r : ℕ} {z : Point} (hj : j < F.pos.m) (hr : r < F.pos.m)
    (ji : i < l.u.I j) (rk : k < l.u.I r)
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.row k r).openTile) : i = k ∧ j = r := by
  rcases lt_trichotomy i k with h | rfl | h
  · exact (l.row_sep hj hr ji rk h a b).elim
  · obtain ⟨u,v,hu,hU,_,_,x,_⟩ := l.axes a
    obtain ⟨p,q,hp,hP,_,_,s,_⟩ := l.axes b
    exact ⟨rfl,index_eq hu hU hp hP (by linarith only [x,s,l.origin hj ji,l.origin hr rk])⟩
  · exact (l.row_sep hr hj rk ji h b a).elim

end Reset

end SquarePacking.WastedSpace.ThreeAngles
