module

public import SquarePacking.WastedSpace.BelowInteger.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite schedule for an entire trapezoid

Given scalar bounds throughout the reachable slopes, take a full step
while it fits. A positive lower bound A on each advance forces a crossing
after at most S/A full steps. No list of blocks is part of the input.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

def initial (χ z R g : ℝ) := ⌈(χ + z * R) / d z g⌉₊
def increment (m : ℕ) (g : ℝ) := ⌊m * q g - 2⌋₊

/-- For a fixed height increment j and row cap U, a full step advances
at least A, changes the slope by at most K and costs at most C. -/
structure Rates (z g : ℝ) (j : ℕ) (U A K C : ℝ) : Prop where
  slope : 0 < d z g
  next : 0 < d z (g + κ z g)
  bend : κ z g ≤ K
  ordered : z ≤ (j * q (g + κ z g) - κ z g) * d z (g + κ z g)
  distance : A ≤ progress z g U j
  loss : stepCost z g U ≤ C

variable {u χ z S R g₀ U A K C D : ℝ}

/-- A scalar sufficient condition for an end packing. The choices of
integer starts, numbers of columns and final clipping height are internal. -/
theorem end_bound (hz : 0 < z) (pχ : 0 ≤ χ) (hg : 0 < g₀)
    (large : 2 ^ 34 ≤ u) (wide : 2 * u ^ 2 ≤ R) (base : 3 * R ≤ S)
    (pa : 0 < A) (pk : 0 ≤ K) (pc : 0 ≤ C) :
    let m := initial χ z R g₀
    let j := increment m g₀
    2 ≤ m * q g₀ → m + (S / A + 1) * j ≤ U →
    (∀ g ∈ Icc g₀ (g₀ + S / A * K),
      Rates z g j U A K C ∧ marginTest u χ z S R g₀ g U D) →
    Fits univ (trapezoid χ z S)
      (area χ z S - ((S / A + 1) * C + leftCost u χ z R g₀ + D)) := by
  intro m j big cap tests
  have pr := (show 0 ≤ 2 * u ^ 2 by positivity).trans wide
  have ps : 0 ≤ S := by linarith
  have start := (tests g₀ ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩).1.slope
  obtain ⟨B₀,first⟩ := first_start hg start (add_nonneg pχ (mul_nonneg hz.le pr)) big
  by_contra fail
  have step (i : ℕ) :
      ∃ (s g : ℝ) (B : ℕ) (E : ℝ),
        R + i * A ≤ s ∧ s ≤ S - 2 * R ∧
        g₀ ≤ g ∧ g ≤ g₀ + i * K ∧ E ≤ i * C ∧
        Run χ z R g₀ s g B E ∧ Ready χ z s g j (m + j + i * j) B := by
    induction i with
    | zero =>
      exact ⟨R,g₀,B₀,0,by simp,by linarith,le_rfl,by simp,by simp,
        Run.first χ z R hg B₀,by rw [Nat.zero_mul,Nat.add_zero]; exact first⟩
    | succ i ih =>
      obtain ⟨s,g,B,E,lo,hi,pg,kg,fee,run,ready⟩ := ih
      have count : (i : ℝ) ≤ S / A := (le_div_iff₀ pa).mpr (by linarith only [lo,hi,pr])
      have upper : ((m + j + i * j : ℕ) : ℝ) ≤ U := by
        push_cast
        linarith only [cap,mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α := ℝ) j)]
      have slope := hg.trans_le pg
      obtain ⟨rate,edge⟩ := tests g ⟨pg,kg.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right count pk))⟩
      obtain ⟨P,low,high,dist,reach⟩ := ready.proposal hz slope rate.slope rate.next
        upper (pa.le.trans rate.distance)
      rcases le_or_gt (advance s z g B P) (S - 2 * R) with fits | past
      · obtain ⟨B',le,after⟩ := ready.next_start hz slope rate.slope rate.next rate.ordered low high
        have cost := (ready.cost hz slope rate.slope rate.next upper low high).trans rate.loss
        refine ⟨_,_,_,_,?_,fits,pg.trans (le_add_of_nonneg_right
          (bend_pos hz slope rate.slope).le),?_,?_,
          run.next hz slope rate.slope rate.next ready.roof P le,?_⟩
        · push_cast
          linarith only [lo,dist,rate.distance]
        · push_cast
          linarith only [kg,rate.bend]
        · push_cast
          linarith only [fee,cost]
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact after
      have pack := run.stop_at ready hz pχ ps slope pg rate.slope rate.next large wide
        upper edge reach hi past
      exact (fail (pack.lower (by linarith only [fee,rate.loss,
        mul_le_mul_of_nonneg_right count pc]))).elim
  obtain ⟨i,large⟩ := exists_nat_gt (S / A)
  obtain ⟨s,_,_,_,lo,hi,_⟩ := step i
  linarith only [lo,hi,pr,(div_lt_iff₀ pa).mp large]

end SquarePacking.WastedSpace.BelowInteger.Block
