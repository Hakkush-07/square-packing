module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Propagating a staggered junction without assuming a packing -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {G : ι → Prop} {h ρ σ : ℝ} {i j : ι}

/-- Near a corner two tiles can overlap in an arbitrarily small square.
Only request linear separation when one projection overlaps substantially. -/
structure CoverPatch (X Y : ι → ℝ) (G : ι → Prop) (h ρ : ℝ) : Prop where
  nn : 0 ≤ h
  pr : 0 < ρ
  sr : ρ ≤ 1 / 10
  small : 256 * h ≤ ρ
  ysep : ∀ {i j}, G i → G j → i ≠ j → |X j - X i| ≤ 1 - ρ / 64 → 1 - 2 * h ≤ |Y j - Y i|
  xsep : ∀ {i j}, G i → G j → i ≠ j → |Y j - Y i| ≤ 1 - ρ / 64 → 1 - 2 * h ≤ |X j - X i|
  fill : ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → ∃ k, G k ∧
    |X k - x| ≤ 1 / 2 + h ∧ |Y k - y| ≤ 1 / 2 + h

namespace CoverPatch

variable (P : CoverPatch X Y G h ρ)
include P

theorem swap : CoverPatch Y X G h ρ := by
  refine ⟨P.nn, P.pr, P.sr, P.small, P.xsep, P.ysep, ?_⟩
  intro x y hx hy
  obtain ⟨k,hk,a,b⟩ := P.fill y x hy hx
  exact ⟨k,hk,b,a⟩

theorem signed (s : |σ| = 1) : CoverPatch X (fun i => σ * Y i) G h ρ := by
  refine ⟨P.nn,P.pr,P.sr,P.small,?_,?_,?_⟩
  · intro i j hi hj ne small
    rw [← mul_sub, abs_mul, s, one_mul]
    exact P.ysep hi hj ne small
  · intro i j hi hj ne small
    rw [← mul_sub, abs_mul, s, one_mul] at small
    exact P.xsep hi hj ne small
  intro x y hx hy
  obtain ⟨k,hk,a,b⟩ := P.fill x (σ * y) hx (by rwa [abs_mul,s,one_mul])
  have sq : σ ^ 2 = 1 := by rw [← sq_abs,s,one_pow]
  refine ⟨k,hk,a,?_⟩
  rw [show σ * Y k - y = σ * (Y k - σ * y) by linarith only [congrArg (· * y) sq],
    abs_mul,s,one_mul]
  exact b

theorem pitch (hi : G i) (hj : G j) (xi : |X i| ≤ 2) (xj : |X j| ≤ 2)
    (yi : |Y i| ≤ 2) (yj : |Y j| ≤ 2) (off : |X j - X i| ≤ 1 - ρ / 16)
    (lo : 0 < Y j - Y i) (up : Y j - Y i ≤ 3 / 2) :
    |Y j - Y i - 1| ≤ 2 * h := by
  have pr := P.pr
  have small := P.small
  have sep := P.ysep hi hj (by rintro rfl; linarith) (by linarith)
  rw [abs_of_pos lo] at sep
  refine abs_le.mpr ⟨by linarith, ?_⟩
  by_contra! bad
  obtain ⟨k,hk,dx,dy⟩ := P.fill ((X i + X j) / 2) ((Y i + Y j) / 2)
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp xi,abs_le.mp xj]))
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp yi,abs_le.mp yj]))
  have a : 0 < Y k - Y i := by linarith [abs_le.mp dy]
  have b : 0 < Y j - Y k := by linarith [abs_le.mp dy]
  have s := P.ysep hi hk (by rintro rfl; linarith)
    (abs_le.mpr (by constructor <;> linarith only [abs_le.mp dx,abs_le.mp off,small,pr]))
  have t := P.ysep hk hj (by rintro rfl; linarith)
    (abs_le.mpr (by constructor <;> linarith only [abs_le.mp dx,abs_le.mp off,small,pr]))
  rw [abs_of_pos a] at s
  rw [abs_of_pos b] at t
  linarith only [s,t,up,small,P.sr]

theorem corner (hi : G i) (hj : G j) (xi : X i = 0) (yi : Y i = 0)
    (dx : X j ∈ Icc (ρ / 2) (1 - ρ / 2)) (dy : Y j ∈ Icc (3 / 4) (5 / 4)) :
    ∃ k, |X k - 1| ≤ 2 * h ∧ |Y j - Y k - 1| ≤ 2 * h := by
  have h₀ := P.nn
  have pr := P.pr
  have sr := P.sr
  have sm := P.small
  obtain ⟨k,hk,x,y⟩ := P.fill (1 / 2 + ρ / 8) (1 / 2 - ρ / 8)
    (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  have sy := P.ysep hi hj (by rintro rfl; linarith [dy.1])
    (abs_le.mpr (by constructor <;> linarith [dx.1,dx.2]))
  rw [yi, sub_zero, abs_of_pos (by linarith [dy.1] : 0 < Y j)] at sy
  have ax := abs_le.mp x
  have ay := abs_le.mp y
  have kx : |X k| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  have ky : |Y k| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  have a := P.swap.pitch hi hk (by rw [yi]; norm_num) ky (by rw [xi]; norm_num) kx
    (abs_le.mpr (by constructor <;> linarith)) (by linarith) (by linarith)
  rw [xi, sub_zero] at a
  refine ⟨k,a,P.pitch hk hj kx (abs_le.mpr ?_) ky (abs_le.mpr ?_)
    (abs_le.mpr ?_) ?_ ?_⟩ <;>
    first | constructor <;> linarith [dx.1,dx.2,dy.1,dy.2] | linarith [dy.1,dy.2]

end CoverPatch

theorem CoverPatch.advance
    (P : CoverPatch (fun k => X k - X i) (fun k => Y k - Y i) G h ρ)
    (hi : G i) (hj : G j) (sign : |σ| = 1)
    (dx : X j - X i ∈ Icc (ρ / 2) (1 - ρ / 2))
    (dy : σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4)) :
    ∃ k, stepError X Y σ i j k ≤ 24 * h / ρ := by
  obtain ⟨k,pitch,gap⟩ := (P.signed sign).corner hi hj (sub_self _) (by simp) dx dy
  have sq : σ ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
  have eq : σ * (Y j - Y i) - σ * (Y k - Y i) - 1 = σ * (Y j - Y k - σ) := by
    linarith only [sq]
  rw [eq, abs_mul, sign, one_mul] at gap
  refine ⟨k,(add_le_add pitch gap).trans ?_⟩
  rw [le_div_iff₀ P.pr]
  nlinarith only [P.nn, mul_le_mul_of_nonneg_right P.sr P.nn]

end SquarePacking.SquareCovering.Sharp
