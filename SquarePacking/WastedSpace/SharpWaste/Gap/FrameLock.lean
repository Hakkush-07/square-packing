module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameCost
public import SquarePacking.WastedSpace.SharpWaste.Gap.HalfPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vertical phase control outside a single set of columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

variable {ι : Type*} [Finite ι] {q : ι → UnitSquare} {H : Finset ι}
    {a b l u t h ε j k x y v c p : ℝ} {B : Set Point}

/-- Only comparisons on the same column at one distance are needed.
The exceptional set can depend on that distance. -/
def HorizontalTest (q : ι → UnitSquare) (a b l u c p h ε : ℝ) (B : Set Point) :=
  ∀ x ∈ Icc a b, ∀ j ∈ Icc l u, ∀ k ∈ Icc l u, k - j = h →
    (x, j) ∉ B → (x, k) ∉ B → ∀ i m, (x, j) ∈ (q i).openTile → (x, k) ∈ (q m).openTile →
    ‖horizontalPhase c p x j (q i) - horizontalPhase c p x k (q m)‖ ≤ ε

private theorem oscillation (hp : p ≠ 0) (per : h = |1 / (2 * p)|) (len : k - j = h) :
    ‖mode p k - mode p j‖ = 2 := by
  rcases le_total 0 (1 / (2 * p)) with hi|lo
  · rw [abs_of_nonneg hi] at per
    rw [show k = j + 1 / (2 * p) by linarith]
    exact half_oscillation hp j
  rw [abs_of_nonpos lo] at per
  rw [norm_sub_rev,show j = k + 1 / (2 * p) by linarith]
  exact half_oscillation hp k

private theorem column_pair (f : FrameBudget q H a b l u t h ε B)
    (r : RowPair q H a b l u t h ε B j k)
    (dis : Pairwise fun i m => Disjoint (q i).openTile (q m).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (nv : 0 ≤ v) (angle : v * h ≤ 2) (hp : p ≠ 0) (per : h = |1 / (2 * p)|)
    (flat : HorizontalTest q a b l u c p h ε B)
    {β : ℝ → ℂ} (control : ColumnControl q H l u β)
    (left : TestColumn q H a b l u ε B j k x)
    (right : TestColumn q H a b l u ε B j k y) (xy : x ≤ y) :
    ‖β y - β x‖ ≤ 16465 * ε := by
  let := Fintype.ofFinite ι
  have frame := r.frame dis high f.step.le left right xy
  obtain ⟨i,_,bl⟩ := f.occupied x left.inside j r.bottom.inside left.bottom
  obtain ⟨m,_,br⟩ := f.occupied y right.inside j r.bottom.inside right.bottom
  obtain ⟨s,_,tl⟩ := f.occupied x left.inside k r.top.inside left.top
  obtain ⟨n,_,tr⟩ := f.occupied y right.inside k r.top.inside right.top
  have err := flat x left.inside j r.bottom.inside k r.top.inside r.length
    left.bottom left.top i s bl tl
  have test := frame.product low bl br tl tr control left.clean right.clean r.bottom.inside c p
  rw [oscillation hp per r.length] at test
  linarith only [test,err,f.price r left right frame nv angle,
    left.loss f.tol.le,right.loss f.tol.le]

/-- One reference phase works throughout the rectangle. The excluded
points belong to B or lie above the same small set X of abscissas. -/
theorem FrameBudget.lock (f : FrameBudget q H a b l u t h ε B)
    (dis : Pairwise fun i m => Disjoint (q i).openTile (q m).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) (low : ∀ i ∉ H, |(q i).angle| ≤ v)
    (nv : 0 ≤ v) (angle : v * h ≤ 2) (hp : p ≠ 0) (per : h = |1 / (2 * p)|)
    (flat : HorizontalTest q a b l u c p h ε B) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (4 * (ε * (b - a))) ∧ ∀ z ∈ Icc a b ×ˢ Icc l u,
      z.1 ∉ X → z ∉ B → ‖axialPhase q z - w‖ ≤ 16473 * ε := by
  obtain ⟨j,k,r⟩ := f.pair
  obtain ⟨X,mx,cx,good⟩ := f.usable_columns r
  obtain ⟨β,control⟩ := column_control q H l u dis high
  have ns := mul_nonneg f.tol.le f.width.le
  have room : 4 * (ε * (b - a)) < b - a := by
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left f.width (by linarith [f.small])
  obtain ⟨x,hx,out⟩ := (OffLines.outside mx cx).pick (by positivity) room
  have ref := good x out hx
  refine ⟨β x,control.2.1 _,X,mx,cx,?_⟩
  intro z hz keep ok
  have col := good z.1 keep hz.1
  obtain ⟨i,_,hit⟩ := f.occupied z.1 hz.1 z.2 hz.2 ok
  have close := (control.interior dis high col.clean hz.2 hit).trans (col.loss f.tol.le)
  have pair : ‖β z.1 - β x‖ ≤ 16465 * ε := by
    rcases le_total x z.1 with le|le
    · exact column_pair f r dis high low nv angle hp per flat control ref col le
    rw [norm_sub_rev]
    exact column_pair f r dis high low nv angle hp per flat control col ref le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (β z.1) _).trans
    ((add_le_add close pair).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste.Gap
