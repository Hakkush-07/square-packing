module

public import SquarePacking.WastedSpace.CompressionAngles.Accounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full end bound at the fourth-orientation scale -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- A lower count for the whole end and for the tiles that do not need
the extra wall tilt. The same witness realizes both estimates. -/
def EndSupply (f : Frame) (w h q : ℝ) (A : Set ℝ) (S : Finset ℝ) : Prop :=
  ∃ P : ℝ → ℝ, 0 ≤ P ∧ f.area w h - 5000 * q ^ 6 ≤ ∑ θ ∈ S, P θ ∧
    Supplies A (f.trapezoid w h) (f.area w h - 4000 * q ^ 3) P

namespace Cut

variable {e : End} (g : Cut e)

theorem bound {q : ℝ} (b : g.Limits q) {A : Set ℝ} {S : Finset ℝ}
    (z : 0 ∈ S) (a : e.α ∈ S) (sub : (S : Set ℝ) ⊆ A)
    (extra : Real.arccos (1 - e.p) ∈ A)
    (close : ∀ i < e.I, e.w + e.f.t * (i * e.d) ≤
      (e.J i : ℝ) + (e.m - (e.J i : ℝ)) * e.c + e.s + (1 - e.c))
    (first : (e.J 0 : ℝ) ≤ 20 * q ^ 3)
    (height : e.h ≤ q ^ 5) (margin : e.h - e.I * e.d ≤ 50 * q ^ 2)
    (rise : e.f.t * e.h ≤ 5) (lift : e.w ≤ e.W + 1)
    (slant : (e.s + (1 - e.c)) * q ^ 2 ≤ 6) (ds : e.d ≤ 2) :
    EndSupply e.f e.w e.h q A S := by
  have hq := b.large
  have qp : 1 ≤ q := by linarith
  have t2 : 1 ≤ q ^ 2 := one_le_pow₀ qp
  have t3 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ qp (by decide)
  have t6 : q ^ 3 ≤ q ^ 6 := pow_le_pow_right₀ qp (by decide)
  have uh : e.I * e.d ≤ e.h := by
    linarith [e.room, e.Dn, mul_nonneg (Nat.cast_nonneg e.m) e.pp.le]
  have tilts : e.I * e.d * (e.s + (1 - e.c)) ≤ 6 * q ^ 3 := by
    have s := mul_le_mul_of_nonneg_right (uh.trans height)
      (add_nonneg e.sp.le (sub_nonneg.mpr e.cl.le))
    linarith only [s, mul_le_mul_of_nonneg_right slant (by positivity : 0 ≤ q ^ 3)]
  have slope : e.f.t * (e.I * e.d) * e.d ≤ 10 := by
    have h := (mul_le_mul_of_nonneg_left uh e.f.ht.le).trans rise
    linarith only [mul_le_mul h ds e.dp.le (by norm_num)]
  have tail : (e.h - e.I * e.d) * (e.w - e.W + e.f.t * e.h) ≤ 300 * q ^ 2 := by
    have up : e.w - e.W + e.f.t * e.h ≤ 6 := by linarith
    linarith only [mul_le_mul up margin (sub_nonneg.mpr uh) (by norm_num)]
  have row : e.W * (e.d - 1 + e.p) ≤ 24 * q ^ 2 := by
    have d : e.d - 1 ≤ e.p := by
      rw [← e.step]
      have se : e.s ≤ 1 := by linarith [Real.neg_one_le_sin e.α, e.sin]
      linarith [e.cl, mul_le_of_le_one_right e.pp.le se]
    rw [b.scale]
    linarith only [mul_le_mul_of_nonneg_right b.pu (sq_nonneg q),
      mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ q ^ 4)]
  have total : e.f.area e.w e.h - 1000 * q ^ 3 ≤ e.number + g.middle + g.wallArea := by
    unfold End.number
    linarith only [e.column_budget close, g.free_area, first, tilts, slope, tail, row, t2, t3]
  obtain ⟨P, hp, inS, pack⟩ := g.supply b z a sub extra
  exact ⟨P, hp, by linarith only [g.walls_size b, total, inS, t6, t2, t3],
    pack.lower (by linarith only [total]) le_rfl⟩

end Cut

end SquarePacking.WastedSpace.CompressionAngles
