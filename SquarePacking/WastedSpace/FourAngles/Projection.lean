module

public import SquarePacking.WastedSpace.FourAngles.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! # Projecting slots onto a tilted row above a curved cut -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Profile

variable {f : Frame} (g : Profile f)


def Q (x : ℝ) := f.c * x + f.p * g.F x

theorem project (x : ℝ) : g.Q x = f.a * x - f.p * g.V x := by
  unfold Q F
  linear_combination x * f.slope

theorem Q_bounds {x y : ℝ} (xy : x ≤ y) :
    f.c * (y-x) ≤ g.Q y - g.Q x ∧ g.Q y - g.Q x ≤ f.a * (y-x) := by
  constructor
  · unfold Q
    linarith only [mul_le_mul_of_nonneg_left (g.bounds xy).1 f.pnn]
  · rw [g.project,g.project]
    linarith only [mul_le_mul_of_nonneg_left (g.mono xy) f.pnn]

theorem Q_mono : StrictMono g.Q := by
  intro x y lt
  linarith only [(g.Q_bounds lt.le).1,mul_pos f.cpos (sub_pos.mpr lt)]

theorem solve (x d : ℝ) (hp : 0 ≤ d) : ∃ y, g.Q y = g.Q x + d := by
  have c : Continuous g.Q := by
    have h := g.cont
    unfold Q F
    fun_prop
  have a : x ≤ x + 2*d := by linarith
  have b := (g.Q_bounds a).1
  unfold Frame.c at b
  have z : g.Q x + d ∈ Icc (g.Q x) (g.Q (x+2*d)) :=
    ⟨by linarith, by linarith only [b,mul_le_mul_of_nonneg_right f.small hp,hp]⟩
  obtain ⟨y,_,e⟩ := intermediate_value_Icc a c.continuousOn z
  exact ⟨y,e⟩

end Profile

structure Reset (f : Frame) where
  h : Scale f
  g : Profile f
  u : Pulse f
  W : ℝ
  b : ℕ
  wide : W ∈ band f (resetWidth f)
  size : (b : ℝ) ∈ Icc ((f.m : ℝ)/2) (2 * f.m)

namespace Reset

variable {f : Frame} (l : Reset f)

def pitch (_l : Reset f) := f.a + 10 * f.t * f.p
def X₀ (i j : ℕ) :=
  Classical.choose (l.g.solve (l.u.L i + f.p) (max 0 ((j : ℝ) - l.u.L i)) (le_max_left ..))

def row (i j : ℕ) :=
  tileAt f.γ (l.X₀ i j) (l.g.F (l.X₀ i j) + i * l.pitch)

theorem pitch_lo : 1 ≤ l.pitch := by
  unfold pitch
  linarith only [f.alo,f.ht,mul_nonneg f.ht.le f.pnn]

theorem pitch_hi : l.pitch ≤ 1 + f.t + 11 * f.t * f.p := by
  unfold pitch
  linarith only [f.ahi,mul_le_mul_of_nonneg_left f.t_le f.ht.le,sq_nonneg f.t]

theorem origin {i j : ℕ} (hj : j < f.m) (a : i < l.u.I j) :
    l.g.Q (l.X₀ i j) = l.g.Q (l.u.L i + f.p) + ((j : ℝ) - l.u.L i) := by
  have e := Classical.choose_spec (l.g.solve (l.u.L i + f.p)
    (max 0 ((j : ℝ) - l.u.L i)) (le_max_left ..))
  unfold X₀
  exact e.trans (by rw [max_eq_right (sub_nonneg.mpr (l.u.active_slot l.h hj a).1)])

theorem start_bounds {i j : ℕ} (hj : j < f.m) (a : i < l.u.I j) :
    l.u.L i + f.p ≤ l.X₀ i j ∧
    l.X₀ i j ≤ l.u.L i + f.p + f.c * ((j : ℝ) - l.u.L i) + 4 * xi f ∧
    (j : ℝ) - 1 ≤ l.X₀ i j := by
  have eq := l.origin hj a
  have lo : l.u.L i + f.p ≤ l.X₀ i j := by
    apply l.g.Q_mono.le_iff_le.mp
    linarith only [eq,(l.u.active_slot l.h hj a).1]
  rw [l.g.project,l.g.project] at eq
  have w := congrArg (fun z => f.c * z) eq
  have v := congrArg (fun z => (l.X₀ i j - (l.u.L i + f.p)) * z) f.ca
  have p : 0 ≤ l.g.V (l.u.L i + f.p) := by
    rw [← l.g.zero]
    exact l.g.mono (by linarith [f.pp, Nat.cast_nonneg (α := ℝ) (l.u.L i)])
  have x := mul_le_mul_of_nonneg_left (l.g.size (l.X₀ i j)) f.cpos.le
  refine ⟨lo, ?_, ?_⟩
  · linarith only [w,v,x,mul_le_of_le_one_left (xi_pos f).le f.cle,
      mul_nonneg f.cpos.le (mul_nonneg f.pnn p)]
  · have g := mul_le_mul_of_nonneg_left (l.g.mono lo) (mul_nonneg f.cpos.le f.pnn)
    have r : f.t * j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) f.ht.le).trans_eq l.h.tm
    have low : (j : ℝ) - 1 ≤ l.u.L i + f.p + f.c * ((j : ℝ) - l.u.L i) := by
      unfold Frame.c
      linarith only [r,f.pp,mul_nonneg f.ht.le (Nat.cast_nonneg (α := ℝ) (l.u.L i))]
    linarith only [w,v,g,low]

end Reset


end SquarePacking.WastedSpace.FourAngles
