module

public import SquarePacking.SquareCovering.Construction.Stacks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the tilt for an exact two-column reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

/-- Set `R = N + 1/2 - r` and choose `z R = 1`. A pair of pieces then
advances by `2 R` vertically and two units horizontally. The next pair
has exactly the same geometry. -/
structure Scale where
  N : ℕ
  z : ℝ
  β : ℝ
  q : ℝ
  r : ℝ
  large : 100 ≤ (N : ℝ)
  hz : 0 < z
  hb : 0 < β
  hq : 0 < q
  sq : β ^ 2 = 1 + z ^ 2
  tilt : (1 + z) ^ 2 = 1 + q ^ 2
  margin : 20 * (q + z) ≤ r
  small : r ≤ 1 / 4
  tune : z * (N + 1 / 2 - r) = 1

namespace Scale

variable (s : Scale)

/-- Vertical half-period. -/
def R := (s.N : ℝ) + 1 / 2 - s.r
def W := (s.N : ℝ) - 1 - s.r
def D := (s.N : ℝ) + 1 - s.r
def p := s.q + s.z
def g := 1 + s.z
def F := (s.N : ℝ) - s.r - 2 * s.p

/-- The same actual three angles are used on both bands. -/
def angles : Set ℝ := {0, Real.arctan (-s.z), Real.arctan s.q}

theorem upright : 0 ∈ s.angles := by simp [angles]
theorem down : Real.arctan (-s.z) ∈ s.angles := by simp [angles]
theorem up : Real.arctan s.q ∈ s.angles := by simp [angles]

theorem count {L c : ℝ} (h : Build s.angles c (box L L)) :
    (number 3 L : ℝ) ≤ c := by
  classical
  let A : Finset ℝ := {0, Real.arctan (-s.z), Real.arctan s.q}
  have eq : (A : Set ℝ) = s.angles := by ext; simp [A, angles]
  rw [← eq] at h
  refine h.count ?_
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add
    ((Finset.card_insert_le ..).trans (by simp)) (le_refl 1))

theorem hp : 0 < s.p := add_pos s.hq s.hz
theorem hg : 0 < s.g := add_pos zero_lt_one s.hz
theorem hr : 0 < s.r := by linarith [s.margin, s.hq, s.hz]
theorem hN : 0 < s.N := by exact_mod_cast (show (0 : ℝ) < s.N by linarith [s.large])
theorem slack : 20 * s.p ≤ s.r := s.margin
theorem p_small : s.p ≤ 1 / 80 := by linarith [s.slack, s.small]
theorem zp : s.z ≤ s.p := by unfold p; linarith [s.hq]
theorem qp : s.q ≤ s.p := by unfold p; linarith [s.hz]
theorem g_sq : s.g ^ 2 = 1 + s.q ^ 2 := s.tilt
theorem p_sq : s.p ^ 2 = 2 * s.z + 2 * s.z * s.p := by
  unfold p
  linarith [s.tilt]
theorem reset : s.z * s.R = 1 := s.tune
theorem step : s.D + s.F + 2 * s.p = 2 * s.R := by unfold D F R; ring
theorem RN : (s.N : ℝ) ≤ s.R := by unfold R; linarith [s.small]
theorem NR : s.R ≤ (s.N : ℝ) + 1 := by unfold R; linarith [s.hr]
theorem zN : s.z * s.N ≤ 1 :=
  (mul_le_mul_of_nonneg_left s.RN s.hz.le).trans_eq s.reset
theorem Nz : 1 ≤ s.z * (s.N + 1 : ℝ) :=
  s.reset.symm.trans_le (mul_le_mul_of_nonneg_left s.NR s.hz.le)
theorem zN' : s.z * (s.N + 6 : ℝ) ≤ 2 := by linarith [s.zN, s.zp, s.p_small]
theorem bs : 1 < s.β := by nlinarith [s.sq, s.hb, sq_pos_of_pos s.hz]
theorem b_up : s.β ≤ 1 + s.z ^ 2 := by nlinarith [s.sq, s.bs]
theorem b_two : s.β ≤ 2 := by nlinarith [s.b_up, s.hz, s.zp, s.p_small]
theorem Wpos : 0 < s.W := by unfold W; linarith [s.large, s.small]
theorem WN : s.W ≤ s.N := by unfold W; linarith [s.hr]
theorem Dpos : 0 < s.D := by unfold D; linarith [s.large, s.small]
theorem Fpos : 0 < s.F := by unfold F; linarith [s.large, s.small, s.p_small]

/-- Throughout a pair the sloping wall is at most three units beyond `N`. -/
theorem wall {x y : ℝ} (right : x ≤ s.W + s.z * y)
    (top : y ≤ 2 * s.R + s.p * x) : x ≤ s.N + 3 := by
  have h := mul_le_mul_of_nonneg_left top s.hz.le
  have c : s.z * s.p * (s.N + 3 : ℝ) ≤ 2 * s.p := by
    linarith only [mul_le_mul_of_nonneg_left s.zN' s.hp.le, mul_pos s.hz s.hp]
  have k : 0 < 1 - s.z * s.p := by nlinarith [s.hz, s.zp, s.p_small]
  apply le_of_mul_le_mul_left _ k
  linarith only [c, s.p_small, h, right, s.WN, s.reset]

end Scale

end SquarePacking.SquareCovering.Construction
