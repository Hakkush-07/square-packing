module

public import SquarePacking.Deficiency.StripCover.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing interfaces without a separate area estimate

At fixed cut the face of a given tile is read at the same intrinsic
height on entry and exit. The sum across the strip therefore uses
only 1−cos θ. The exterior columns contribute zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

/-- A finite row array with common labels. At interface i the difference
of the two label phases agrees modulo one with the adjusted arc offset.
In particular one may translate labels by the cumulative signed travel. -/
structure Scan (N k : ℕ) (c : ℕ → Arc) (e : ℕ → ℝ) where
  W : Window N
  S : ℕ → Stack
  m : ℝ
  ε : ℕ → ℝ
  H : ℝ
  u : ℝ
  nh : 0 ≤ H
  nu : 0 ≤ u
  height : ∀ y, W.weight y ≤ H
  pair : ∀ i ≤ k, Interface (S i) (S (i + 1)) N i m (ε i)
  change : ∀ i ≤ k, W.rate * (S (i + 1)).variation N i (-1) ≤ u
  tilt : ∀ i ≤ k + 1, (c i).tilt = (S i).tilt W
  shift : ∀ i ≤ k, Int.fract ((c i).finish - (c (i + 1)).start) =
    Int.fract ((S i).phase - (S (i + 1)).phase)
  left : ∀ z, (S 0).trace W 0 1 z = 0
  right : ∀ z, (S (k + 1)).trace W k (-1) z = 0
  cap : ∀ i < k, ∀ j ≤ N, ((S (i + 1)).tile j).inclination ≤ |(c (i + 1)).tilt| + e i

variable {N k : ℕ} {c : ℕ → Arc} {e : ℕ → ℝ}

def projectionLoss (c : ℕ → Arc) (k : ℕ) (e : ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, e i * (2 * |(c (i + 1)).tilt| + e i)

namespace Scan

variable (G : Scan N k c e)

def trimming := ∑ i ∈ Finset.range (k + 1),
  trimCost (G.S i) (G.S (i + 1)) N (G.ε i) G.H

def fee (i : ℕ) := charge G.W (G.S i) (G.S (i + 1)) i G.u

def difference (i : ℕ) (z : ℝ) :=
  (G.S (i + 1)).trace G.W i (-1) z - (G.S i).trace G.W i 1 z

theorem telescope (a b : ℕ → ℝ) (zero : b 0 = 0) (last : a k = 0) :
    (∑ i ∈ Finset.range (k + 1), (a i - b i)) =
      ∑ i ∈ Finset.range k, (a i - b (i + 1)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ a, Finset.sum_range_succ' b,
    last, zero, add_zero, add_zero, Finset.sum_sub_distrib]

theorem across (z : ℝ) : 2 * (∑ i ∈ Finset.range (k + 1), G.difference i z) ≤
    energy c k + projectionLoss c k e := by
  have first : (G.S 0).trace G.W (0 : ℕ) 1 z = 0 := by simpa using G.left z
  unfold difference
  rw [telescope (fun i => (G.S (i + 1)).trace G.W i (-1) z)
    (fun i => (G.S i).trace G.W i 1 z) first (G.right z),
    Finset.mul_sum, energy, Nat.Ico_zero_eq_range, projectionLoss, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact (G.S (i + 1)).projection G.W i z _ _ (G.cap i (Finset.mem_range.mp hi))

private theorem local_bounds {t κ : ℝ} (nt : 0 ≤ t) (nk : 0 ≤ κ) (sk : κ ≤ 1)
    (budget : 6 * G.u ≤ κ * t) (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
    let R := trimCost (G.S i) (G.S (i + 1)) N (G.ε i) G.H
    (∀ z, G.fee i z ≤ G.difference i z + R) ∧
      (1 - κ) * gap c t i ≤ 2 * (∫ z, G.fee i z ∂unitPeriod) + 2 * R := by
  have ik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [gap, Arc.coeff, G.tilt i (by omega), G.tilt (i + 1) (by omega), G.shift i ik]
  exact (G.pair i ik).charge_bounds G.W G.nh G.height (G.change i ik) nt G.nu nk sk budget

/-- A direct replacement for the area and midpoint estimates (O11)–(O14).
The energy coefficient is one. The shift loss is absorbed at either end
of the offset range, including the full overlap at zero. -/
theorem price_of_across {t κ P : ℝ}
    (across : ∀ z, 2 * (∑ i ∈ Finset.range (k + 1), G.difference i z) ≤ P)
    (nt : 0 ≤ t) (nk : 0 ≤ κ) (sk : κ ≤ 1)
    (budget : 6 * G.u ≤ κ * t) :
    (1 - κ) * totalPrice c t k ≤ P + 4 * G.trimming := by
  let I := Finset.range (k + 1)
  have int (i) (_ : i ∈ I) : Integrable (G.fee i) unitPeriod := charge_integrable ..
  have pt (z) : 2 * (∑ i ∈ I, G.fee i z) ≤
      P + 2 * G.trimming := by
    have b := Finset.sum_le_sum (s := I) fun i hi =>
      (G.local_bounds nt nk sk budget i hi).1 z
    rw [Finset.sum_add_distrib] at b
    unfold I at *
    unfold trimming
    linarith only [across z, b]
  have upper := integral_mono ((integrable_finsetSum I int).const_mul 2) (integrable_const _) pt
  rw [integral_const_mul, integral_finsetSum _ int, mean_const] at upper
  have cost := Finset.sum_le_sum (s := I) fun i hi =>
    (G.local_bounds nt nk sk budget i hi).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at cost
  rw [totalPrice, Nat.Ico_zero_eq_range]
  unfold trimming at *
  unfold I at *
  linarith only [upper, cost]

theorem price_bound {t κ : ℝ} (nt : 0 ≤ t) (nk : 0 ≤ κ) (sk : κ ≤ 1)
    (budget : 6 * G.u ≤ κ * t) :
    (1 - κ) * totalPrice c t k ≤ energy c k + projectionLoss c k e + 4 * G.trimming :=
  G.price_of_across G.across nt nk sk budget

end Scan

end SquarePacking.Deficiency.StripCover
