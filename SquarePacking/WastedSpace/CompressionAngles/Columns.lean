module

public import SquarePacking.WastedSpace.Staircase.Bands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilted columns in the ends of compressed bands -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- Combine a finite list of disjoint open regions. -/
theorem fit_sum {A : Set ℝ} {U : Set Point} (n : ℕ) (V : ℕ → Set Point) (b : ℕ → ℝ)
    (fit : ∀ i < n, Fits A (V i) (b i)) (sub : ∀ i < n, V i ⊆ U)
    (sep : ∀ i < n, ∀ j < n, i < j → ∀ z ∈ V i, z ∈ V j → False) :
    Fits A U (∑ i ∈ Finset.range n, b i) := by
  let T (m : ℕ) := {z | ∃ i < m, z ∈ V i}
  suffices ∀ m ≤ n, Fits A (T m) (∑ i ∈ Finset.range m, b i) by
    refine (this n le_rfl).mono ?_ le_rfl
    rintro z ⟨i, hi, hz⟩
    exact sub i hi hz
  intro m
  induction m with
  | zero =>
    intro _
    exact Fits.of_family (fun i : Fin 0 => Fin.elim0 i) (by simp)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ]
    refine (ih (by omega)).add (fit m h) ?_ (fun z hz => ⟨m, by omega, hz⟩) ?_
    · rintro z ⟨i, hi, hz⟩
      exact ⟨i, by omega, hz⟩
    · rintro z ⟨i, hi, hz⟩
      exact sep i (by omega) m h hi z hz

/-- In the coordinates of a band, the ceiling is x = w + f.t * y.
The columns run along (c, -s), with unit normal (s, c). The spacing d
is measured in the coordinate y + p*x. -/
structure End where
  f : Frame
  w : ℝ
  h : ℝ
  W : ℕ
  m : ℕ
  I : ℕ
  α : ℝ
  c : ℝ
  s : ℝ
  p : ℝ
  d : ℝ
  D : ℝ
  Dn : 0 ≤ D
  J : ℕ → ℕ
  cos : Real.cos α = c
  sin : Real.sin α = -s
  cp : 0 < c
  cl : c < 1
  sp : 0 < s
  pp : 0 < p
  pc : p * c = s
  step : c + p * s = d
  cd : c * d = 1
  base : (W : ℝ) ≤ w
  tall : W ≤ m
  room : D + m * p + I * d ≤ h
  mono : Monotone J
  low : ∀ i < I, J i ≤ W
  top : ∀ i < I, (J i : ℝ) + (m - (J i : ℝ)) * c + s ≤ w + f.t * (i * d)

namespace End

variable (e : End)

theorem dp : 0 < e.d := by
  rw [← e.step]
  exact add_pos e.cp (mul_pos e.pp e.sp)

def cut (i : ℕ) : ℝ := e.D + e.m * e.p + i * e.d

theorem cut_mono : Monotone e.cut := by
  intro i j le
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast le) e.dp.le) _

def slab (i : ℕ) : Set Point :=
  {z | z ∈ e.f.trapezoid e.w e.h ∧ (e.J i : ℝ) < z.1 ∧
    e.cut i < z.2 + e.p * z.1 ∧ z.2 + e.p * z.1 < e.cut (i+1)}

def tile (i j : ℕ) : UnitSquare := tileAt e.α (e.J i + j * e.c)
  (e.cut i - e.p * e.J i - j * e.s)

theorem coords {i j : ℕ} {z : Point} (hz : z ∈ (e.tile i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = e.J i + (j + u) * e.c + v * e.s ∧
      z.2 = e.cut i - e.p * e.J i - (j + u) * e.s + v * e.c ∧
      z.2 + e.p * z.1 = e.cut i + v * e.d := by
  obtain ⟨u, v, hu, hU, hv, hV, hx, hy⟩ := inside_tile hz
  rw [e.cos, e.sin] at hx hy
  refine ⟨u, v, hu, hU, hv, hV, by linarith, by linarith, ?_⟩
  rw [hx, hy]
  linear_combination (j + u) * e.pc + v * e.step

theorem column {A : Set ℝ} (ang : e.α ∈ A) (i : ℕ) (hi : i < e.I) :
    Fits A (e.slab i) ((e.m : ℝ) - e.J i) := by
  have le := (e.low i hi).trans e.tall
  have eq : ((e.m - e.J i : ℕ) : ℝ) = (e.m : ℝ) - e.J i := Nat.cast_sub le
  apply Fits.of_family (fun j : Fin (e.m - e.J i) => e.tile i j) (by simp [eq]) (fun _ => ang)
  · intro j z hz
    obtain ⟨u, v, hu, hU, hv, hV, hx, hy, hxy⟩ := e.coords hz
    have ju : (j.val : ℝ) + u < e.m - (e.J i : ℝ) := by
      have l : (j.val : ℝ) + 1 ≤ ((e.m - e.J i : ℕ) : ℝ) := by exact_mod_cast j.isLt
      linarith
    have jl : 0 < (j.val : ℝ) + u := by positivity
    have xmin : (e.J i : ℝ) < z.1 := by linarith [mul_pos jl e.cp, mul_pos hv e.sp]
    have ymin : (i : ℝ) * e.d < z.2 := by
      unfold cut at hy
      have hs := mul_lt_mul_of_pos_right ju e.sp
      have sp := mul_lt_of_lt_one_right e.pp e.cl
      rw [e.pc] at sp
      have hsp := mul_le_mul_of_nonneg_left sp.le
        (sub_nonneg.mpr (Nat.cast_le.mpr le : (e.J i : ℝ) ≤ e.m))
      linarith only [hy, hs, hsp, mul_pos hv e.cp, e.Dn]
    have ymax : z.2 + e.p * z.1 < e.cut (i+1) := by
      unfold cut at *
      push_cast
      linarith [mul_lt_mul_of_pos_right hV e.dp]
    have xp := lt_of_le_of_lt (Nat.cast_nonneg _) xmin
    have hi' := e.cut_mono (show i+1 ≤ e.I from hi)
    refine ⟨⟨xp, ?_, lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) e.dp.le) ymin,
      ?_⟩, xmin, by linarith [mul_pos hv e.dp], ymax⟩
    · unfold Frame.X
      linarith only [hx, e.top i hi, mul_lt_mul_of_pos_right ju e.cp,
        mul_lt_mul_of_pos_right hV e.sp, mul_lt_mul_of_pos_left ymin e.f.ht]
    · have end_le : e.cut e.I ≤ e.h := e.room
      linarith [mul_pos e.pp xp]
  · intro i j z h g
    obtain ⟨u, v, hu, hU, _, _, hx, _, hz⟩ := e.coords h
    obtain ⟨a, b, ha, hA, _, _, hx', _, hz'⟩ := e.coords g
    have eqv := mul_right_cancel₀ e.dp.ne' (add_left_cancel (hz.symm.trans hz'))
    rw [eqv] at hx
    apply Fin.ext
    exact index_eq hu hU ha hA (mul_right_cancel₀ e.cp.ne'
      (add_left_cancel (add_right_cancel (hx.symm.trans hx'))))

end End

end SquarePacking.WastedSpace.CompressionAngles
