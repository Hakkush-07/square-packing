module

public import SquarePacking.SquareCovering.Sharp.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both full-phase ratios on straight columns in the sharp regime -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

/-- Equation (2.3), without a flatness hypothesis. Put e = x⁻²⁴, d = e² and
take W comparable with Ld. The discarded widths and heights are O(L/x) and
O((W/e)/x), respectively. Both translates use the same exceptions. -/
theorem straight_ratio {A α : ℝ} (pa : 0 < A) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∃ X ≥ (2 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x W δ u : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → X ≤ x →
      (n - L ^ 2 : ℝ) ≤ W → x ^ 36 ≤ W → W ≤ A * x ^ 72 → L ≤ W * x ^ 48 →
      0 < δ → δ ≤ Real.pi / 8 → |u| ≤ x ^ 48 →
      let d := 1 / x ^ 48
      let F := physicalPhase t L .horizontal
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * W * x ^ 47) ∧
        ∀ a ∈ Icc 0 L, a ∉ U →
        ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (2 * W * x ^ 23) ∧
          ∀ y ∈ Icc 0 L, y ∉ V → ∀ {T : ℝ}, (T + α) * d ≤ δ / 2 →
          ‖vector t L δ (a, y)‖ ∈ Icc (3 * α * d) (T * d) →
          ‖F (a, y)‖ = 1 ∧ ∀ h ∈ ({u, -u} : Set ℝ),
            ‖F (a, y + h) / F (a, y) - gridPhase (-h * (vector t L δ (a, y)).re)‖ ≤
              1 / x + 2 * Real.pi * T ^ 2 * d := by
  obtain ⟨P, pp, X, x2, flat⟩ := middle_flat pa ha
  obtain ⟨C, pc, ratio⟩ := column_ratio ha ha'
  refine ⟨P + C + 3, by positivity, X, x2, ?_⟩
  intro n t L x W δ u c hl opt big ew lb up size hp hs hu d F
  have hx : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have pw := lt_of_lt_of_le (show 0 < x ^ 36 by positivity) lb
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have de : d ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hx) |>.trans (by norm_num)
  have tx : 1 / x ≤ 1 := (div_le_one px).mpr hx
  have shift : |u| ≤ 1 / d := by simpa [d, one_div] using hu
  obtain ⟨U, mu, su, good⟩ := flat c hl opt big ew lb up size
  obtain ⟨V, mv, sv, fit⟩ := ratio c hl opt (by unfold d; positivity : 0 < d) de hp hs
    (by positivity) tx shift (by positivity : 0 < W * x ^ 23)
  obtain ⟨Z, mz, sz, single⟩ := clean_columns c hl opt .horizontal u (W * x ^ 23)
  have width := ratio_width pc hx ew lb sv
  have top : 1 / x * (1 / x ^ 48) ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) tx).trans
      (pow_le_one₀ (by unfold d; positivity : 0 ≤ d) de)
  have width' := ratio_width (by norm_num : (0 : ℝ) < 3) hx ew lb
    (sz.trans (ENNReal.ofReal_le_ofReal (le_div_iff₀ (by positivity) |>.mpr
      (mul_le_of_le_one_right (by positivity) top))))
  refine ⟨U ∪ V ∪ Z, (mu.union mv).union mz, ?_, ?_⟩
  · apply (measure_union_le ..).trans ((add_le_add ((measure_union_le ..).trans
      (add_le_add su width)) width').trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  intro a hit out
  obtain ⟨I, mi, si, hi⟩ := fit a (fun bad => out (Or.inl (Or.inr bad)))
  obtain ⟨J, mj, sj, hj⟩ := single a (fun bad => out (Or.inr bad))
  refine ⟨I ∪ J, mi.union mj, (measure_union_le ..).trans ((add_le_add si sj).trans_eq ?_), ?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  intro y hy keep T room band
  obtain ⟨base, ends⟩ := hj y (fun bad => keep (Or.inr bad))
  have norm : ‖F (a, y)‖ = 1 := by unfold F; rw [base]; exact norm_axialPhase ..
  refine ⟨norm, fun h hh => ?_⟩
  have inside : (a, y) ∈ box 0 L := by
    rw [mem_box_iff]; simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero,
      abs_of_nonneg hit.1, abs_of_nonneg hy.1] using And.intro hit.2 hy.2
  have res := hi y (fun bad => keep (Or.inl bad)) inside
    (good a hit (fun bad => out (Or.inl (Or.inl bad))) y hy) room band h hh
  have nz : F (a, y) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; norm_num)
  rw [← mul_one ‖_‖, ← norm, ← norm_mul, sub_mul, div_mul_cancel₀ _ nz,
    mul_comm (gridPhase _)]
  have target : F (a, y + h) = character t L .horizontal ((a, y) + (0, h)) := by
    simpa [F] using ends h hh
  rw [target, norm]
  unfold F
  rw [base]
  exact res

end SquarePacking.SquareCovering.Sharp
