module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Restarted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical error and floor deletion for long profiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ}

theorem long_size (grid : LongGrid F r W M e α β K J A ρ ξ D h γ S Q)
    (pw : 0 < W) (sg : γ ≤ 1 / 10) (small : β ≤ W / 4) (i : ↥S) :
    W ≤ 2 * (Q i).M ∧ ∀ t ∈ Icc (Q i).l (Q i).r,
      (Q i).width t ≤ 3 * W ∧ (Q i).width t ≤ 3 * (Q i).M := by
  have keep := grid.tube i
  have mass := keep.mass
  rw [cell_width] at mass
  have size : W ≤ 2 * (Q i).M := by nlinarith
  refine ⟨size,?_⟩
  intro t ht
  rw [keep.start,keep.stop] at ht
  have b := (grid.retained i).2.2.1 t ht
  rw [cell_width] at b
  rw [Tube.width,keep.left,keep.right,keep.pos]
  constructor <;> linarith [abs_le.mp b]

/-- Drop a whole entering cell when its floor is too high. -/
theorem floor_width (grid : LongGrid F r W M e α β K J A ρ ξ D h γ S Q)
    (hl : 0 ≤ L) (pw : 0 < W) (sg : γ ≤ 1 / 10) (small : β ≤ W / 4) (nf : 0 ≤ ξ)
    {b : ℝ} (pb : 0 < b) (T : Finset ↥S)
    (bad : ∀ i ∈ T, b / 4 ≤ (Q i).floor / (Q i).M) :
    b * (T.card * W) ≤ 8 * ξ * ((diskArea 200).toReal * P.waste) := by
  have total := sum_budgets (T := Q) (S := T) hl grid.parallel (fun i _ => (grid.tube i).axis)
    (fun i _ => (grid.tube i).scaled.toBasic)
  have fee (i) (hi : i ∈ T) : b * W ≤ 8 * ξ * (Q i).budget := by
    have sz := (long_size grid pw sg small i).1
    have p : 0 < (Q i).M := by linarith
    have bnd := (le_div_iff₀ p).mp (bad i hi)
    rw [(grid.tube i).scaled.floorSize] at bnd
    linarith [mul_le_mul_of_nonneg_left sz pb.le]
  have z := Finset.sum_le_sum fee
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at z
  linarith only [z,mul_le_mul_of_nonneg_left total nf]

/-- Physical area, without a factor for the number of material paths. -/
theorem long_transfer :
    ∃ C Y : ℝ, 0 < C ∧ 0 < Y ∧
    ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {d : TransportDirection} {s r W M e α β K J A ρ ξ D h γ : ℝ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
      {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ} {R : ↥S → Work} {η κ : ℝ},
    LongGrid F r W M e α β K J A ρ ξ D h γ S Q → 0 < W → γ ≤ 1 / 10 → β ≤ W / 4 →
    0 < K → 0 < D → (D + Y) * β < δ →
    (∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
    ∃ E : Point → ℝ≥0∞, Measurable E ∧
      (∫⁻ z, E z) ≤ ENNReal.ofReal ((6 * W + 3) * C * ((diskArea 200).toReal * P.waste)) ∧
      ∀ z : Point, ∀ i, z.2 ∈ Icc (R i).first (R i).last → z.1 ∈ strip (Q i) z.2 →
      ENNReal.ofReal |magnitude P.pinwheelCompletion δ d z - uncut (Q i) (R i) z.2| ≤ E z := by
  obtain ⟨C,pc,grad⟩ := directional_gradients
  obtain ⟨Y,py,real⟩ := real_windows
  refine ⟨C,Y,pc,py,?_⟩
  intro n L δ P hl hp hs d s r W M e α β K J A ρ ξ D h γ F S Q R η κ grid pw sg small pk pd
    thin ready
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨m,cost⟩ := strip_sum Q R ready hd hp pc.le
  refine ⟨_,m,?_,?_⟩
  · rw [cost]
    apply ENNReal.ofReal_le_ofReal
    have total := sum_budgets (T := Q) (S := Finset.univ) hl grid.parallel
      (fun i _ => (grid.tube i).axis) (fun i _ => (grid.tube i).scaled.toBasic)
    apply le_trans _ (mul_le_mul_of_nonneg_left total
      (by positivity : 0 ≤ (6 * W + 3) * C))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨B,H,data⟩ := ready i
    exact area_error data hd hp hs pc.le (grad _ hd hp hs _) pw
      (fun t ht => (long_size grid pw sg small i).2 t (extends_time data ht))
  intro z i ht hx
  obtain ⟨B,H,data⟩ := ready i
  have keep := grid.tube i
  have lt := (mul_le_mul_of_nonneg_left (grid_budget grid i)
    (show 0 ≤ D + Y by positivity)).trans_lt thin
  have scalar := real hd hp hs data.toBasic pk keep.scaled.seedTilt lt
  have t := extends_time data ht
  have y : z.1 ∈ closedStrip (Q i) z.2 := ⟨hx.1.le,hx.2.le⟩
  have h := profile_error data.toBasic hd hp (grad _ hd hp hs _) keep.slope t y
    (scalar _ t _ y) (R i)
  rw [keep.axis] at h
  exact (ENNReal.ofReal_le_ofReal h).trans (strip_le Q R i ht hx)

end SquarePacking.WastedSpace.SharpWaste.Gap
