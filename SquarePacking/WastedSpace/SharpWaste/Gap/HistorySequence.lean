module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryRuns
import Mathlib.Tactic.FieldSimp

/-! # Arbitrarily small occupation error on a hypothetical sharp sequence -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Charging Filter Real FourAngles
open scoped Topology

/-- The error in physical occupation, with the initial flux of each
ordinary step, is at most err times x^36 on the measured sample.
The same grid controls the transfers to the first leaf, cut losses
and running unions of the intervals on growth blocks. The off-interval
phase test and the thin-strip bound hold on that grid as well. -/
theorem history_sequence {r H ε radius err : ℝ} (hr : 0 < r) (hu : r < 1)
    (ph : 0 ≤ H) (pe : 0 < ε) {D : ℕ} (pd : 0 < D)
    (pr : 1 ≤ radius) (price : 0 < err)
    {k n : ℕ → ℕ} (P : ∀ i, Packing (Fin (n i)) (k i + r) (k i + r))
    (grow : Tendsto k atTop atTop) (three : ∀ i, (P i).UsesAtMost 3)
    (conv : Tendsto (fun i => (P i).waste / (k i + r) ^ (3 / 5 : ℝ))
      atTop (𝓝 (coefficientAt r))) :
    ∀ᶠ g : ℕ in atTop, ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ stride : ℕ in atTop,
      ∀ κ > (0 : ℝ), let m := stride * (g * D)
        ∃ e ∈ Ioc 0 κ, ∃ q ∈ Ioc 0 e, ∃ τ ∈ Ioc 0 (e / (m * optimizer r)),
          ∀ᶠ i : ℕ in atTop, HistoryRuns (P i) r H ε θ e q τ radius err g stride (g * D) := by
  have finer : Tendsto (fun g : ℕ => g * D) atTop atTop :=
    tendsto_atTop_mono (fun g => Nat.le_mul_of_pos_right g pd) tendsto_id
  filter_upwards [sampled_sequence hr hu ph pe pd P grow three conv,
    finer.eventually (history_runs hr hu pr price),eventually_gt_atTop 0,
    eventually_ge_atTop (D ^ 2),finer.eventually (eventually_ge_atTop 2)]
    with g select use pg big two
  have len : (g : ℝ) / ((g * D : ℕ) : ℝ) = 1 / D := by push_cast; field_simp
  have block : (g : ℝ) / ((g * D : ℕ) : ℝ) ≤ 1 := by
    rw [len]
    exact one_div_le_one_div_of_le (by norm_num) (show (1 : ℝ) ≤ D by exact_mod_cast pd)
      |>.trans_eq (one_div_one)
  have tiny : 1 / ((g * D : ℕ) : ℝ) ≤ ((g : ℝ) / ((g * D : ℕ) : ℝ)) ^ 3 := by
    rw [len,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (by
        rw [Nat.cast_mul,pow_succ]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast big) (Nat.cast_nonneg D))
  have half : 1 / ((g * D : ℕ) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two)
  obtain ⟨θ,pt,haveMesh⟩ := select
  refine ⟨θ,pt,?_⟩
  let S := 2 * (1 - r) / optimizer r ^ 2
  have ps : 0 < S := by
    have := sub_pos.mpr hu
    have := optimizer_pos hu
    unfold S
    positivity
  filter_upwards [haveMesh,eventually_gt_atTop 0,
    thin_grid H (optimizer r) S g (Nat.mul_pos pg pd) pt.1] with stride run pk ready
  intro κ pc m
  let η := 10 * (S + 1) / (m : ℝ)
  have pn : 0 < η := by unfold η m; positivity
  obtain ⟨e,ce,q,cq,τ,ct,board⟩ :=
    run (min κ (min 1 (η / stride))) (lt_min pc (lt_min zero_lt_one (by positivity)))
  have both := le_min_iff.mp (ce.2.trans (min_le_right ..))
  have acc : stride * e ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp both.2
  refine ⟨e,⟨ce.1,ce.2.trans (min_le_left ..)⟩,q,cq,τ,ct,?_⟩
  filter_upwards [board,phase_band hr hu ph pe P grow three conv,grow.eventually
    (use (g := g) (H := H) (ε := ε) (θ := θ) (q := q) pg pk block tiny half
      both.1 ct ph pt.1 ready acc)] with i sample phase upgrade
  exact upgrade (P i) sample phase

end SquarePacking.WastedSpace.SharpWaste.Gap
