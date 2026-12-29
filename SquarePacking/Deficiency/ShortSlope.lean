module

public import SquarePacking.Deficiency.ShortSlope.Input
public import SquarePacking.Deficiency.ShortSlope.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short-window slopes from the physical phase

The only packing-dependent smallness bound here is on the initial
tilt and swept waste. The weight, floor and cutoff bounds can be
chosen uniformly. The resulting input feeds directly into the
fixed-offset area estimate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows

/-- W10 for short steps in either direction. The scale β controls
both the tilt budget and the integral floor. In particular, no bound
on a sum of height increments is required of the caller. -/
theorem short_input :
    ∃ C > (0 : ℝ), ∀ {K J ρ η κ ξ R : ℝ},
      0 < K → 0 < J → 0 < ρ → 0 < η → 0 < κ → 0 < ξ → 0 < R →
    ∃ e > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ β N : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Q.Basic → Kernel Q.w Q.D Q.M Q.L N →
      Q.D ≤ R * Q.M → Q.D * Q.L ≤ R → Q.L ≤ e → Q.D * N ≤ e →
      δ ≤ e → 0 ≤ β → β ≤ e * δ → ξ * β ≤ Q.floor → Q.tilt (K + J + C) ≤ R * β →
      ∀ χ : ℝ → ℝ, Measurable χ → (∀ x, χ x ∈ Icc 0 1) → (∀ x ∈ Icc 0 (R * β), χ x = 1) →
      ∀ u v : ℝ, Q.l + 2 ≤ u → u ≤ v → v ≤ Q.r - 3 →
        ShortInput Q K J ρ η κ u v (along Q χ) := by
  obtain ⟨C, pc, tilt⟩ := window_tilt
  refine ⟨C, pc, ?_⟩
  intro K J ρ η κ ξ R pK pJ pr pt pk pf pR
  let X := R + 52 * R / ρ ^ 2
  have px : 0 < X := by unfold X; positivity
  obtain ⟨e, pe, small⟩ := tolerance pr pt pk pf pR px
  refine ⟨e, pe, ?_⟩
  intro ι tile δ β N Q hd hp hs data W ratio shape change osc cap nβ rel floor budget
    χ meas range flat u v left order right
  have le : R * β ≤ X * β :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) nβ
  have seed := (tilt_le (J := K) data (by linarith : K ≤ K + J + C)).trans budget
  have localTilt := (tilt_le (J := J) data (by linarith : J ≤ K + J + C)).trans budget
  have run : rowError (Q.tilt K) ρ ≤ X * β := by
    unfold rowError X
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left seed
      (by norm_num : (0 : ℝ) ≤ 52)) (sq_nonneg ρ)).trans
    rw [add_mul]
    exact (show 52 * (R * β) / ρ ^ 2 = 52 * R / ρ ^ 2 * β by ring).le.trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨ready, cost⟩ := small data hp nβ pK cap rel floor change shape osc
    (seed.trans le) (localTilt.trans le) run
  refine from_cost hd hp hs ready W ratio meas range ?_ left order right cost
  intro z hz
  have wide (t) (ht : t ∈ Icc Q.l Q.r) : Q.F.position t Q.a + 3 ≤ Q.F.position t Q.b := by
    have room := data.room _ ht
    unfold Tube.width at room
    linarith [data.wide]
  have fieldBound := (tilt tile hd hp hs Q.d Q.F data.order data.time data.anchor wide z hz).1
  have bound := (tilt_le (J := C) data (by linarith : C ≤ K + J + C)).trans budget
  exact flat _ ⟨norm_nonneg _, fieldBound.trans bound⟩

end SquarePacking.Deficiency.ShortSlope
