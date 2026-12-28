module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Angles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering an actual tile at the sampling cap
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans

/-- A scaled cap realized, up to the error of smoothing and clipping, by
an actual tile. This records the inclination before any averaging. -/
def TileCap {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (b ε : ℝ) :=
  ∃ i, |(P.tile i).inclination * (L ^ (1 / 5 : ℝ)) ^ 2 - b / 2| ≤ 2 * ε

theorem raw_tile {L : ℝ} {n : ℕ} {P : Packing (Fin n) L L}
    {δ h d κ z : ℝ} (hl : 0 ≤ L) (pd : 0 < δ) (sd : δ ≤ Real.pi / 8)
    (nh : 0 ≤ h) (single : SingleHigh P.pinwheelCompletion δ h d)
    {p : Point} (eq : z = ‖capField P.pinwheelCompletion δ p‖)
    (above : κ < z) (small : rawFactor * wasteAt P.pinwheelCompletion p ≤ κ) :
    ∃ i, |z - (P.tile i).inclination| ≤ κ := by
  obtain ⟨θ,witness,_,_,bound⟩ := (Classical.choose_spec raw_error).2 _
    (P.pinwheelCompletion_disjoint hl hl) pd sd nh single p
  rw [← eq] at bound
  unfold rawFactor at small
  have approx : |z - θ| ≤ κ := by
    linarith only [bound,small,abs_nonneg (z - θ)]
  have pos : 0 < θ := by linarith only [above,(abs_le.mp approx).2]
  rcases witness with zero | ⟨i,hi⟩
  · exact (pos.ne' zero).elim
  rcases i with i|i
  · rw [hi] at approx
    exact ⟨i,approx⟩
  rw [show (P.pinwheelCompletion (.inr i)).inclination = 0 from
    gridSquare_inclination (i.1.gridIndex i.2)] at hi
  exact (pos.ne' hi).elim

/-- Choose the largest actual inclination below the sampling cap with
twice the tolerance. If it lies below the old cap, reduce the latter. -/
theorem tile_cap {x b ε : ℝ} {n : ℕ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)}
    {G : Set ℝ} {g : ℝ → ℝ}
    (px : 0 < x) (nb : 0 ≤ b) (pe : 0 < ε) (ne : G.Nonempty)
    (top : ∀ t ∈ G, g t ≤ (b / 2 + ε) / x ^ 12)
    (near : ∀ t ∈ G, ∃ i, |g t - (P.tile i).inclination| ≤ ε / x ^ 12) :
    ∃ b' ∈ Icc 0 b, TileCap P b' ε ∧ ∀ t ∈ G, g t ≤ (b' / 2 + ε) / x ^ 12 := by
  classical
  let val := fun i => (P.tile i).inclination * x ^ 12
  let I := Finset.univ.filter (fun i => val i ≤ b / 2 + 2 * ε)
  have local_bound (t) (ht : t ∈ G) : ∃ i ∈ I, g t * x ^ 12 ≤ val i + ε := by
    obtain ⟨i,hi⟩ := near t ht
    have cap := (le_div_iff₀ (by positivity)).mp (top t ht)
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos px 12), ← abs_mul,sub_mul] at hi
    obtain ⟨lo,up⟩ := abs_le.mp hi
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩,?_⟩
    · unfold val
      linarith only [cap,lo]
    unfold val
    linarith only [up]
  obtain ⟨t,ht⟩ := ne
  obtain ⟨i,hi,_⟩ := local_bound t ht
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image I val ⟨i,hi⟩
  have upper := (Finset.mem_filter.mp hj).2
  have nv : 0 ≤ val j := mul_nonneg (P.tile j).inclination_nonneg (by positivity)
  refine ⟨min b (2 * val j),⟨le_min nb (by positivity),min_le_left ..⟩,⟨j,?_⟩,?_⟩
  · have eq : (x ^ 30) ^ (1 / 5 : ℝ) = x ^ 6 := by
      rw [← Real.rpow_natCast_mul px.le, show (↑(30 : ℕ) : ℝ) * (1 / 5) = 6 by norm_num]
      norm_num
    rw [eq,← pow_mul]
    change |val j - _| ≤ 2 * ε
    rcases le_total b (2 * val j) with h|h
    · rw [min_eq_left h]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [min_eq_right h]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro t ht
  rcases le_total b (2 * val j) with h|h
  · rw [min_eq_left h]
    exact top t ht
  rw [min_eq_right h,le_div_iff₀ (by positivity)]
  obtain ⟨k,hk,cut⟩ := local_bound t ht
  linarith only [cut,mx k hk]

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
