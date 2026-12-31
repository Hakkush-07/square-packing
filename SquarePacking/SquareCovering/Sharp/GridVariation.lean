module

public import SquarePacking.SquareCovering.Sharp.AxisProfiles
public import SquarePacking.WastedSpace.SharpWaste.Charging.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting the long variation and preserving finiteness on every subinterval -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection}

namespace AxisProfiles

variable (A : AxisProfiles t L δ d)

def upperVar (W μ : ℝ) (U : Set ℝ) (i : ↥A.G) :=
  eVariationOn (fun v => cut μ ((A.Q i).clipped A.F (edge W i) v)) U

def lowCost (W μ : ℝ) :=
  ∑ i : ↥A.G, ENNReal.ofReal W * (A.Q i).low A.F (edge W i) μ

def highCost (W μ : ℝ) :=
  ∑ i : ↥A.G, ENNReal.ofReal W * A.upperVar W μ univ i

def gridTotal (W : ℝ) := ∑ i : ↥A.G, (A.gridTube W i).total (A.Q i).work

def shortTotal (T e : ℝ) :=
  ∑ i : ↥A.I, (ribbons A.F A.σ A.P (2 * T * e) i).total (A.P i).work

def price (W T e : ℝ) := A.gridTotal W + A.shortTotal T e

def FiniteProfiles (W T e : ℝ) :=
  ∀ i, BoundedVariationOn ((A.windows W T e i).value (A.work i))
    (Icc (A.work i).first (A.work i).last)

theorem price_eq (W T e : ℝ) :
    (∑ i, (A.windows W T e i).total (A.work i)) = A.price W T e := by
  rw [Fintype.sum_sum_type]
  rfl

variable {A}

theorem FiniteProfiles.short (fin : A.FiniteProfiles W T e) (i : ↥A.I) :
    BoundedVariationOn (shortValue A.F A.σ A.P (2 * T * e) i)
      (Icc (A.P i).work.first (A.P i).work.last) := fin (.inr i)

variable (D : A.Ready W T e N γ ρ η κ)
include D

theorem Ready.split (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (μ : ℝ) (i : ↥A.G) :
    (A.Q i).low A.F (edge W i) μ + A.upperVar W μ univ i =
      eVariationOn ((A.gridTube W i).value (A.Q i).work)
        (Icc (A.Q i).work.first (A.Q i).work.last) := by
  let R := (A.Q i).work
  let f := (A.Q i).clipped A.F (edge W i)
  have b := (D.grid i).1
  have l : R.first ≤ -2 := by unfold R; linarith [b.first.2,D.start]
  have r : L + 2 ≤ R.last := by unfold R; linarith [b.last.1,D.stop]
  have zero (u) (far : u ≤ -2 ∨ L + 2 ≤ u) : f u = 0 := b.clipped_zero hp hs far
  change eVariationOn (fun u => min (f u) μ) univ +
    eVariationOn (fun u => cut μ (f u)) univ = eVariationOn f (Icc R.first R.last)
  have lr : R.first ≤ R.last := b.time
  have same : f ∘ stopTime R.first R.last = f := by
    funext t
    simp only [Function.comp_apply]
    rcases lt_or_ge t R.first with h | h
    · rw [stopTime,max_eq_left ((min_le_right ..).trans h.le),zero _ (.inl l),
        zero t (.inl (h.le.trans l))]
    rcases le_or_gt t R.last with k | k
    · rw [stopTime_eq ⟨h,k⟩]
    rw [stopTime,min_eq_left k.le,max_eq_right lr,zero _ (.inr r),zero t (.inr (r.trans k.le))]
  rw [variation_split]
  exact le_antisymm (by simpa only [same] using stop_variation lr (f))
    (eVariationOn.mono _ (subset_univ _))

theorem Ready.finite (fin : A.FiniteProfiles W T e) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (μ : ℝ) (i : ↥A.G) :
    (A.Q i).low A.F (edge W i) μ ≠ ⊤ ∧ ∀ U, A.upperVar W μ U i ≠ ⊤ := by
  have bound : (A.Q i).low A.F (edge W i) μ + A.upperVar W μ univ i ≠ ⊤ := by
    rw [D.split hp hs]
    exact fin (.inl i)
  obtain ⟨lo,hi⟩ := ENNReal.add_ne_top.mp bound
  exact ⟨lo,fun U => ne_top_of_le_ne_top hi (eVariationOn.mono _ (subset_univ U))⟩

theorem Ready.grid_charge (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (μ : ℝ) :
    A.lowCost W μ + A.highCost W μ ≤
      ENNReal.ofReal ((1 + γ) / (1 - 5 * γ)) * A.gridTotal W := by
  rw [lowCost,highCost,gridTotal,← Finset.sum_add_distrib,Finset.mul_sum]
  have pm : 0 < 1 - 5 * γ := by linarith [D.small]
  apply Finset.sum_le_sum
  intro i _
  have w := width_ratio (w := W) pm D.taper.le (D.long i).1
    (by nlinarith [D.taper,D.width])
  rw [← mul_add,D.split hp hs,Tube.total,variation,← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith [D.taper]) pm.le)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal w) bot_le

end AxisProfiles

end SquarePacking.SquareCovering.Sharp
