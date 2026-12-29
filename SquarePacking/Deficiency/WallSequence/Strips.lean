module

public import SquarePacking.Deficiency.WallSequence.Mass
public import SquarePacking.Deficiency.WallSequence.Selection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Captured strips with a fixed bound on their number -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates
open WallEndpoints (left right)

theorem small_power : Tendsto (fun E : ℝ => E ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
  rw [neg_div]
  exact tendsto_rpow_neg_atTop (by norm_num)

private theorem choose_tilt {ε : ℝ} (pe : 0 < ε) (A : ℝ) :
    ∃ α > (0 : ℝ), α ≤ 1 / 4 ∧ A * Real.sqrt (3 * α) < ε ^ 2 := by
  have cont : Continuous (fun a : ℝ => A * Real.sqrt (3 * a)) := by fun_prop
  have test := cont.continuousWithinAt (s := Ioi 0) (x := 0)
    (gt_mem_nhds (a := ε ^ 2) (by simp only [mul_zero, Real.sqrt_zero]; positivity))
  obtain ⟨a, pos, small, good⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (a := (0 : ℝ)) (s := Ioi 0))).and ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and (eventually_mem_set.mpr test))).exists
  exact ⟨a, pos, small, good⟩

theorem width_scale {ε B : ℝ} (pe : 0 < ε) (_pb : 0 < B) :
    ∃ K > (0 : ℝ), B / K < ε := by
  have t : Tendsto (fun K : ℝ => B / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds pe))).exists

variable {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

/-- The low-tail constant is fixed before α, then the width constant
before K, and finally κ can depend on both α and K. -/
theorem Limits.strips (f : Limits p i l b h) (pc : 0 < c) {ε : ℝ} (pe : 0 < ε) :
    ∃ N > (0 : ℝ), ∀ᶠ n in atTop,
      let q := p n
      let e := q.E ^ (-1 / 3 : ℝ)
      let R := q.E / e
      let X := q.E / e ^ 2
      ∃ (F : Finset ℤ) (U : Set ℝ), (F.card : ℝ) ≤ N ∧ MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (ε * X) ∧
        (∀ x ∉ U, ∀ t, q.field i (x, t) =
          |traceLine q.P.pinwheelCompletion (q.E ^ (-1 / 12 : ℝ)) (across (direction i)) x t|) ∧
        (∫⁻ w in (Icc (0 : ℝ) q.k \ U) ×ˢ (Icc (-5 : ℝ) (q.k + 5) \ cells R F),
          ENNReal.ofReal (q.field i w ^ 2)) ≤ ENNReal.ofReal (2 * ε ^ 2 * X) := by
  obtain ⟨A, B, _, pb, test⟩ := axis_energy
  obtain ⟨α, pa, sa, tail⟩ := choose_tilt pe A
  obtain ⟨C, pcost, cover⟩ := test pa sa
  obtain ⟨K, pk, width⟩ := width_scale pe pb
  let κ := min 1 ((ε ^ 2 - A * Real.sqrt (3 * α)) / (K ^ 2 * C))
  have positive := sub_pos.mpr tail
  have pos : 0 < κ := lt_min zero_lt_one (div_pos positive (by positivity))
  have main : A * Real.sqrt (3 * α) + K ^ 2 * C * κ ≤ ε ^ 2 := by
    have rel : κ ≤ (ε ^ 2 - A * Real.sqrt (3 * α)) / (K ^ 2 * C) := min_le_right ..
    linarith [(le_div_iff₀ (by positivity : 0 < K ^ 2 * C)).mp rel]
  let Y := c ^ (-(8 / 3 : ℝ))
  have loss := (small_power.const_mul (C / κ)).const_add (B / K)
  have margins := small_power.const_mul (16 * Y ^ 2 + 10 * K ^ 2 * Y)
  simp only [mul_zero, add_zero] at loss margins
  refine ⟨C / κ, by positivity, ?_⟩
  have grow := f.scale_limit pc
  filter_upwards [grow.eventually (admissible pa pos C K),
    grow.eventually (loss.eventually (ge_mem_nhds width)),
    grow.eventually (margins.eventually (ge_mem_nhds (sq_pos_of_pos pe)))]
    with n good width margin
  intro q e R X
  have pl : 0 ≤ (q.k : ℝ) := Nat.cast_nonneg _
  obtain ⟨one, ep, se, big, cut, angle, small, large, tiny, fit⟩ := good
  have pw : 0 ≤ X := div_nonneg q.positive.le (sq_nonneg _)
  obtain ⟨F, U, card, mu, size, lines, energy⟩ := cover q.P pl q.waste one ep se big cut angle
    small (min_le_left ..) large pk tiny fit (across (direction i))
  refine ⟨F, U, (le_div_iff₀ pos).mpr card, mu, size.trans (ENNReal.ofReal_le_ofReal ?_),
    fun x out t => ((lines x out).2 t).1, energy.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have rx : R = e * X := (units q.positive).1
    change B * X / K + C / κ * R ≤ ε * X
    rw [rx]
    exact (show B * X / K + C / κ * (e * X) = (B / K + C / κ * e) * X by ring).le.trans
      (mul_le_mul_of_nonneg_right width pw)
  · refine (mass_bound q pc A α K C κ).trans (mul_le_mul_of_nonneg_right ?_ pw)
    exact (add_le_add main margin).trans_eq (two_mul _).symm

end SquarePacking.Deficiency.WallSequence
