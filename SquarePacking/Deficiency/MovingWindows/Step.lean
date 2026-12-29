module

public import SquarePacking.Deficiency.MovingWindows.Potential
public import SquarePacking.Deficiency.MovingWindows.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short steps and their two ends

On the middle interval use the patched profile. On the end strips
use the signed mean itself. The three reference variations concatenate
exactly. A second copy comes from the cap in the potential. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η B : ℝ}
  {Q : Tube tile δ} {R : Work} {s : ℝ → ℝ} {pay : ℝ≥0∞}

def jump (Q : Tube tile δ) (cap : ℝ) (s a : ℝ → ℝ) :=
  distance Q.M (fun t => potential cap (Q.floor / Q.M) (Q.mean t) (s t) (a t)) Q.l Q.r

def ends (Q : Tube tile δ) (u v : ℝ) :=
  variation Q.M Q.mean Q.l u + variation Q.M Q.mean v Q.r

private theorem outer (M c : ℝ) (g s : ℝ → ℝ) {l r : ℝ} (lr : l ≤ r) :
    distance M (fun t => cut c (difference g s t)) l r ≤
      variation M g l r + variation M s l r := by
  apply (endpoint_le _ M lr).trans
  exact two_variations M fun x _ y _ =>
    (cut_lipschitz ..).trans (difference_change g s x y)

theorem discrepancy_cost (T : Selected Q R ρ η B)
    (h : total Q R s ≤ pay + reference Q R s) :
    distance Q.M (fun t => cut (Q.floor / Q.M) (difference Q.mean s t)) Q.l Q.r ≤
      pay + ends Q R.first R.last + variation Q.M s Q.l Q.r := by
  let g := fun t => cut (Q.floor / Q.M) (difference Q.mean s t)
  have left : Q.l ≤ R.first := by linarith [T.start]
  have right : R.last ≤ Q.r := by linarith [T.stop]
  have middle : distance Q.M g R.first R.last ≤ pay + reference Q R s := by
    apply le_trans _ h
    let f := profile R.centers (difference Q.mean s) id Q.M Q.floor
    have le := endpoint_le f Q.M T.orderTime
    have eq : distance Q.M g R.first R.last = distance Q.M f R.first R.last := by
      simp only [distance, g, f, profile, id_eq, patched_outside T.left, patched_outside T.right]
    rw [eq]
    exact le
  apply (distance_triangle _ g _ R.first _).trans
  apply (add_le_add (outer _ _ _ _ left) (distance_triangle _ g _ R.last _)).trans
  apply (add_le_add le_rfl (add_le_add middle (outer _ _ _ _ right))).trans_eq
  unfold reference ends
  rw [← variation_add Q.M s left (T.orderTime.trans right),
    ← variation_add Q.M s T.orderTime right]
  ac_rfl

theorem step (T : Selected Q R ρ η B) (h : total Q R s ≤ pay + reference Q R s)
    (cap : ℝ) (a : ℝ → ℝ) {j : ℝ} (hj : j ≤ 1) :
    ENNReal.ofReal j * jump Q cap s a ≤ pay +
      (ends Q R.first R.last + distance Q.M a Q.l Q.r +
      2 * (ENNReal.ofReal j * variation Q.M s Q.l Q.r)) := by
  have lr : Q.l ≤ Q.r := by linarith [T.time]
  have cost : jump Q cap s a ≤
      (pay + ends Q R.first R.last + distance Q.M a Q.l Q.r) + 2 * variation Q.M s Q.l Q.r := by
    apply (potential_cost Q.M cap (Q.floor / Q.M) Q.mean s a lr).trans
    apply (add_le_add (add_le_add (discrepancy_cost T h) le_rfl) le_rfl).trans_eq
    rw [two_mul]
    ac_rfl
  apply (mul_le_mul_right cost (ENNReal.ofReal j)).trans
  rw [mul_add, mul_left_comm _ (2 : ℝ≥0∞), ← add_assoc pay, ← add_assoc pay]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr hj)) le_rfl

end SquarePacking.Deficiency.MovingWindows
