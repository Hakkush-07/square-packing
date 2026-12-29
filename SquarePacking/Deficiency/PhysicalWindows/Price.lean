module

public import SquarePacking.Deficiency.PhysicalWindows.Freeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Errors paid at the two ends of a short step -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

variable {U H b ξ V N M cap k C e p : ℝ}

theorem Shape.mass_le (g : Shape Q U H b ξ V N C e) (pc : 0 < C) (pn : 0 < N) :
    Q.M ≤ U := by
  obtain ⟨_, W, _⟩ := g.weight
  have dd : 0 ≤ Q.D := by linarith [g.wide]
  rw [← W.mass]
  apply (setIntegral_mono_on W.cont.integrableOn_Icc
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
    measurableSet_Icc (fun x hx => (W.bound x hx).2)).trans
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left dd, mul_one]
  exact (le_add_of_nonneg_right (mul_nonneg pc.le (mul_nonneg pn.le g.positive))).trans g.gap

def charge (Q : Tube tile δ) (M cap : ℝ) :=
  jump Q cap (reference Q) (penalty Q M)

def edgeCost (Q : Tube tile δ) (Z : ℝ) :=
  ENNReal.ofReal (Z * endWaste Q (Q.l + 2) (Q.r - 3))

theorem discard (g : Shape Q U H b ξ V N C e) (pc : 0 < C) (pn : 0 < N)
    (pm : 0 < M) (px : 0 < ξ) (pk : 0 < k) (hc : 0 ≤ cap) (bound : cap * U ≤ k * b)
    (skip : ¬ active Q b M N cap (reference Q)) :
    charge Q M cap ≤ ENNReal.ofReal (k / N * Q.budget) := by
  obtain ⟨_, W, _⟩ := g.weight
  change ENNReal.ofReal Q.M * ENNReal.ofReal
    |value Q (reference Q) M cap Q.r - value Q (reference Q) M cap Q.l| ≤ _
  by_cases eq : value Q (reference Q) M cap Q.r = value Q (reference Q) M cap Q.l
  · simp [eq]
  have high := lt_of_not_ge fun h => skip ⟨h, eq⟩
  have cost (t) : value Q (reference Q) M cap t ∈ Icc 0 cap := by
    have pa : 0 ≤ penalty Q M t := div_nonneg (translated_nn Q t)
      (mul_nonneg (sub_nonneg.mpr g.order.le) pm.le)
    have fit := potential_bound hc
      (div_nonneg ((mul_nonneg px.le g.positive).trans g.floor) W.pos.le)
      pa (Q.mean t) (reference Q t)
    exact ⟨fit.1, fit.2.trans (min_le_left ..)⟩
  rw [← ENNReal.ofReal_mul W.pos.le]
  apply ENNReal.ofReal_le_ofReal
  have l := cost Q.l
  have r := cost Q.r
  have h : |value Q (reference Q) M cap Q.r - value Q (reference Q) M cap Q.l| ≤ cap :=
    abs_le.mpr ⟨by linarith [l.2, r.1], by linarith [l.1, r.2]⟩
  apply (mul_le_mul (g.mass_le pc pn) h (abs_nonneg _) g.span_pos.le).trans
  rw [mul_comm, div_mul_eq_mul_div, le_div_iff₀ pn]
  linarith only [mul_le_mul_of_nonneg_right bound pn.le, mul_le_mul_of_nonneg_left high.le pk.le]

theorem restore {M cap : ℝ} (pm : 0 < Q.M) (pp : 0 < p)
    (nb : 0 ≤ Q.budget) (error : Q.M * |reference Q Q.r - reference Q Q.l| ≤ p * Q.budget) :
    charge Q M cap ≤ jump Q cap (frozen Q) (penalty Q M) +
      ENNReal.ofReal (2 * p * Q.budget) := by
  have change : |value Q (reference Q) M cap Q.r - value Q (frozen Q) M cap Q.r| ≤
      2 * |reference Q Q.r - reference Q Q.l| := by
    unfold value frozen
    apply (potential_change ..).trans
    rw [sub_self, abs_zero, add_zero, two_mul]
    apply add_le_add _ le_rfl
    exact (cut_lipschitz ..).trans ((abs_abs_sub_abs_le_abs_sub ..).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm]))
  unfold charge jump distance
  rw [← ENNReal.ofReal_mul pm.le, ← ENNReal.ofReal_mul pm.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change Q.M * |value Q (reference Q) M cap Q.r - value Q (reference Q) M cap Q.l| ≤
    Q.M * |value Q (frozen Q) M cap Q.r - value Q (reference Q) M cap Q.l| + _
  apply (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (value Q (frozen Q) M cap Q.r) _).trans (add_le_add change le_rfl))
      pm.le).trans
  linarith only [error]

theorem penalty_cost :
    ∃ B > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ U H b ξ V N C e M : ℝ}
      (Q : Tube tile δ), (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Shape Q U H b ξ V N C e → 0 < C → 0 < N → 0 < M →
      distance Q.M (penalty Q M) Q.l Q.r ≤ ENNReal.ofReal (B / M * Q.budget) := by
  obtain ⟨B, pb, cost⟩ := translated_change
  refine ⟨B, pb, ?_⟩
  intro ι tile δ U H b ξ V N C e M Q hd hp hs g pc pn pm
  obtain ⟨_, W, _⟩ := g.weight
  have h := cost Q hd hp hs g.order.le (by linarith [g.time]) g.anchor Q.r
    ⟨by linarith [g.time], le_rfl⟩
  rw [g.start] at h
  unfold distance penalty
  rw [← ENNReal.ofReal_mul W.pos.le, ← sub_div, abs_div, g.width,
    abs_of_pos (mul_pos g.span_pos pm)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul (g.mass_le pc pn) (div_le_div_of_nonneg_right h (mul_pos g.span_pos pm).le)
    (div_nonneg (abs_nonneg _) (mul_pos g.span_pos pm).le) g.span_pos.le).trans_eq
  have pu := g.span_pos
  field_simp

theorem frozen_remainder (Q : Tube tile δ) (Z M : ℝ) :
    remainder Q Z (Q.l + 2) (Q.r - 3) 1 (frozen Q) (penalty Q M) =
      edgeCost Q Z + distance Q.M (penalty Q M) Q.l Q.r := by
  have zero : eVariationOn (frozen Q) (Icc Q.l Q.r) = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self _
  simp only [remainder, edgeCost, variation, zero, mul_zero, add_zero]

end SquarePacking.Deficiency.PhysicalWindows
