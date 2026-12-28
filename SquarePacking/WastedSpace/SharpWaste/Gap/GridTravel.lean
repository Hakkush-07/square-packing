module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width needed to include the carried endpoint in a grid box -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

def height (G : TransverseFlow w r) (a b t : ℝ) :=
  |G.position t b - G.position t a|

def margin (G : TransverseFlow w r) (A H a b t : ℝ) :=
  A * (height G a b t + 2 * H)

theorem travel (F : TransverseFlow v s) (na : 0 ≤ A) (slow : ∀ z, |v z| ≤ A)
    (u t x : ℝ) : |F.position t x - F.position u x| ≤ A * |t - u| := by
  have le := (F.lipschitz_trajectory (L := ⟨A,na⟩)
    (fun z => (Real.norm_eq_abs _).trans_le (slow z)) x).dist_le_mul t u
  rw [Real.dist_eq,Real.dist_eq] at le
  exact le

variable {x e a b : ℝ}

theorem local_height (na : 0 ≤ A) (slow : ∀ z, |w z| ≤ A)
    (width : A * (2 * W) ≤ H) (hx : |x - e| ≤ 2 * W) (a b : ℝ) :
    height G a b e ≤ height G a b x + 2 * H := by
  have close (u) : |G.position e u - G.position x u| ≤ H :=
    (travel G na slow x e u).trans ((mul_le_mul_of_nonneg_left
      ((abs_sub_comm e x).le.trans hx) na).trans width)
  unfold height
  linarith [abs_sub_le (G.position e b) (G.position x b) (G.position e a),
    abs_sub_le (G.position x b) (G.position x a) (G.position e a),close b,
    (abs_sub_comm (G.position e a) (G.position x a)).symm.le.trans (close a)]

theorem within (pair : TransversePair F G) (na : 0 ≤ A) (slow : ∀ z, |v z| ≤ A)
    (pw : 0 < W) (width : A * (2 * W) ≤ H)
    (small : margin G A H a b e ≤ W / 2) (hx : |x - e| ≤ W) :
    |carryX F G a b x - x| ≤ margin G A H a b e ∧
      |G.position x a - G.position e a| ≤ H ∧
      |G.position (carryX F G a b x) b - G.position e b| ≤ H := by
  let y := carryX F G a b x
  have gw (z) : |w z| ≤ A := by simpa only [pair.normal,abs_neg] using slow z.swap
  have near (t u : ℝ) (ht : |t - e| ≤ 2 * W) :
      |G.position t u - G.position e u| ≤ H :=
    (travel G na gw _ _ _).trans ((mul_le_mul_of_nonneg_left ht na).trans width)
  have start := near x a (by linarith)
  have direct (B : ℝ) (nb : 0 ≤ B) (bv : ∀ z, |v z| ≤ B) :
      |y - x| ≤ B * |G.position y b - G.position x a| := by
    let z := crossingLabel G F a x
    have t := travel F nb bv (leafTime F G a z) (leafTime F G b z) z
    rw [pair.along,pair.along] at t
    unfold leafTime at t
    rw [show leafX F G a z = x from pair.leaf_inverse a x] at t
    exact t
  have upper : |G.position y b - G.position x a| ≤
      height G a b e + 2 * H + 1 / 2 * |y - x| := by
    have add := travel G (show (0 : ℝ) ≤ 1 / 2 by norm_num) pair.symm.slow x y b
    have end' := near x b (by linarith)
    unfold height
    linarith [abs_sub_le (G.position y b) (G.position x b) (G.position x a),
      abs_sub_le (G.position x b) (G.position e b) (G.position x a),
      abs_sub_le (G.position e b) (G.position e a) (G.position x a),
      (abs_sub_comm (G.position e a) (G.position x a)).le.trans start]
  have enough : |y - x| ≤ W := by
    let B := min A (1 / 2)
    have nb : 0 ≤ B := le_min na (by norm_num)
    have bound : B * (height G a b e + 2 * H) ≤ W / 2 := by
      have nh := (mul_nonneg na (show 0 ≤ 2 * W by positivity)).trans width
      exact (mul_le_mul_of_nonneg_right (min_le_left ..)
        (by unfold height; positivity)).trans small
    linarith only [pw,direct B nb (fun z => le_min (slow z) (pair.slow z)),
      mul_le_mul_of_nonneg_left upper nb,bound,
      mul_le_mul_of_nonneg_right (show B ≤ 1 / 2 from min_le_right ..) (abs_nonneg (y - x))]
  have stop := near y b (by linarith [abs_sub_le y x e])
  refine ⟨(direct A na slow).trans (mul_le_mul_of_nonneg_left ?_ na),start,stop⟩
  unfold height
  linarith only [stop,(abs_sub_comm (G.position e a) (G.position x a)).le.trans start,
    abs_sub_le (G.position y b) (G.position e b) (G.position x a),
    abs_sub_le (G.position e b) (G.position e a) (G.position x a)]

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
