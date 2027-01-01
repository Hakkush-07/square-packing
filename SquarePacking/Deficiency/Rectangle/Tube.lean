module

public import SquarePacking.Deficiency.Rectangle.Anchor
public import SquarePacking.WastedSpace.SharpWaste.Spans.ScalarWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilt and accumulated source throughout a retained strip

A label with a large individual cost still has its signed angle bounded
by twice that cost. This lets us integrate over the entire label interval. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Spans

variable {m n : ℕ} {Q : Packing (Fin m) n n} {T : Transport Q} {y H e : ℝ}

def labels (y H : ℝ) := Icc (y - 8 * H) (y + 8 * H)

private theorem swept_bound (g : T.Good y H e) :
    Restart.swept T.F (windowDensity Q.pinwheelCompletion ∘ TransportDirection.horizontal.physical)
      (y - 8 * H) (y + 8 * H) (-5) (n + 5) ≤ H * e := by
  have cw := (continuous_hole_charge (⋃ i, (Q.pinwheelCompletion i).closedTile)ᶜ 200).comp
    TransportDirection.horizontal.physical.continuous
  obtain ⟨ii, eq⟩ := label_mass T.F T.regular cw (y - 8 * H) (y + 8 * H) (duration n)
  exact eq.symm.trans_le ((integral_mono ii T.budget.integrable.integrableOn
    T.budget.density).trans g.mass)

/-- The whole closed tube remains on the signed branch. -/
theorem real_tube :
    ∃ C > (0 : ℝ), ∀ {m n : ℕ} {Q : Packing (Fin m) n n} {T : Transport Q} {y H e : ℝ},
      T.Good y H e → C * (H * e) < cap → ∀ z ∈ labels y H, ∀ t ∈ times n,
        ‖capField Q.pinwheelCompletion cap (t, T.path z t)‖ = |T.angle z t| := by
  obtain ⟨A, pa, tilt⟩ := window_tilt
  obtain ⟨B, pb, real⟩ := scalar_band
  refine ⟨A + B, by positivity, ?_⟩
  intro m n Q T y H e g tiny z hz t ht
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hd := Q.pinwheelCompletion_disjoint hn hn
  have ab : y - 8 * H ≤ y + 8 * H := by linarith [g.size]
  have time : (-5 : ℝ) + 2 ≤ n + 5 := by linarith
  have wide (u) (hu : u ∈ times n) :
      T.F.position u (y - 8 * H) + 3 ≤ T.F.position u (y + 8 * H) := by
    have h := (abs_le.mp (T.budget.width T.regular ab hu)).1
    have c := g.mass.trans g.small
    unfold neighborhoodCost at c
    linarith only [h, c, g.size]
  have zero : anchorTilt Q.pinwheelCompletion cap .horizontal
      (y - 8 * H) (y + 8 * H) (-5) = 0 := by
    have u := cap_outside (P := Q) hn cap_pos cap_range .horizontal
      (.inl (by norm_num : (-5 : ℝ) ≤ -1))
    simp [anchorTilt, u]
  have mem : (T.path z t, t) ∈ sweptRegion T.F (y - 8 * H) (y + 8 * H) (-5) (n + 5) :=
    ⟨ht, (T.F.strictMono_position t).monotone.mapsTo_Icc hz⟩
  have h := (tilt _ hd cap_pos cap_range .horizontal T.F ab time
    (left_mem_Icc.mpr (duration n)) wide _ mem).1
  rw [zero, mul_zero, zero_add] at h
  have b := waste_in_window T.F (section_speed hd cap_pos cap_range .horizontal)
    hd .horizontal ab time wide mem
  apply real _ hd cap_pos cap_range
  apply lt_of_le_of_lt _ tiny
  rw [add_mul]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left (swept_bound g) pa.le))
    (mul_le_mul_of_nonneg_left (b.trans (swept_bound g)) pb.le)

private theorem angle_cost (T : Transport Q) (z : ℝ) {t : ℝ} (ht : t ∈ times n) :
    |T.angle z t| ≤ 2 * T.cost z := by
  by_cases hz : T.cost z ≤ cap / 2
  · exact (T.angle_le hz le_rfl ht).trans (by linarith [T.budget.nonneg z])
  exact (signed_bound (Q.pinwheelCompletion_disjoint (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) cap_pos (t, T.path z t)).trans (by linarith)

/-- The path-dependent factor is integrable. In particular a large cost
on one label does not multiply the length of the strip. -/
theorem source_envelope :
    ∃ A > (0 : ℝ), ∀ {m n : ℕ} {Q : Packing (Fin m) n n} {T : Transport Q} {y H e : ℝ},
      T.Good y H e → (∀ t ∈ times n, |T.source y t| ≤ e) →
      ∀ z ∈ labels y H, ∀ t ∈ times n, |T.source z t| ≤ A * (T.cost z + e) := by
  obtain ⟨C, pc, grad⟩ := field_gradients
  refine ⟨16 * C + 1, by positivity, ?_⟩
  intro m n Q T y H e g source z hz t ht
  let tile := Q.pinwheelCompletion
  have hd := Q.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let d := TransportDirection.horizontal
  let w := windowDensity tile ∘ d.physical
  let f := signedField tile cap ∘ d.physical
  have cg : ContDiff ℝ 1 (signedField tile cap) := (contDiff_signedField _ hd cap_pos).of_le
    (by simp)
  have cf : ContDiff ℝ 1 f := cg.comp d.physical.toContinuousLinearEquiv.contDiff
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have gr (p) (_ : p ∈ sweptRegion T.F (y - 8 * H) (y + 8 * H) (-5) (n + 5)) :
      |transverseDerivative f p| ≤ C * w p := by
    have h := (fderiv ℝ f p).le_opNorm (1, 0)
    rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
    exact h.trans ((d.norm_fderiv_physical cg.differentiable_one p).trans_le
      ((grad tile hd cap_pos cap_range _).1.trans
        (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) pc.le)))
  have cost := (cost_from_density T.F (by linarith [g.size] : y - 8 * H ≤ y + 8 * H)
    (duration n) cf cw gr).trans (mul_le_mul_of_nonneg_left ((swept_bound g).trans g.small) pc.le)
  rw [mul_one] at cost
  let b := min cap (2 * (T.cost z + e))
  have nz := T.budget.nonneg z
  have ne := g.nonneg
  have nb : 0 ≤ b := le_min cap_pos.le (by positivity)
  have low (i) (hi : i ∈ ({z, y} : Set ℝ)) (u) (hu : u ∈ times n) : |T.angle i u| ≤ b := by
    apply le_min (signed_bound hd cap_pos (u, T.path i u))
    apply (angle_cost T i hu).trans
    rcases hi with rfl | hi
    · linarith
    have eq : i = y := hi
    rw [eq]; linarith [g.center]
  have cmp := source_compare T.F (d := .horizontal) hd cap_pos cap_small hz g.middle
    (left_mem_Icc.mpr (duration n)) ht nb ((min_le_left ..).trans cap_small) low
  have osc : |T.source z t - T.source y t| ≤ 8 * (2 * (T.cost z + e)) * C :=
    cmp.trans ((mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 8 * b)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..)
        (by norm_num)) pc.le))
  linarith only [(abs_sub_abs_le_abs_sub ..).trans osc, source t ht, nz]

end SquarePacking.Deficiency.Rectangle
