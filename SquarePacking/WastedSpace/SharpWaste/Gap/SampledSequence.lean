module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SampledBoards
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The order of limits on a hypothetical sharp sequence -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Charging Filter Real FourAngles
open scoped Topology

/-- For a fixed reciprocal block size 1/D, take g observations per
block. The board limit is innermost. There is no requirement that
the angle set be the same at different sequence indices. -/
theorem sampled_sequence {r H ε : ℝ} (hr : 0 < r) (hu : r < 1)
    (ph : 0 ≤ H) (pe : 0 < ε) {D : ℕ} (pd : 0 < D)
    {k n : ℕ → ℕ} (P : ∀ i, Packing (Fin (n i)) (k i + r) (k i + r))
    (grow : Tendsto k atTop atTop) (three : ∀ i, (P i).UsesAtMost 3)
    (conv : Tendsto (fun i => (P i).waste / (k i + r) ^ (3 / 5 : ℝ))
      atTop (𝓝 (coefficientAt r))) :
    ∀ᶠ g : ℕ in atTop, ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ stride : ℕ in atTop,
      ∀ κ > (0 : ℝ), let m := stride * (g * D)
        ∃ e ∈ Ioc 0 κ, ∃ q ∈ Ioc 0 e, ∃ τ ∈ Ioc 0 (e / (m * optimizer r)),
          ∀ᶠ i : ℕ in atTop, SampledRuns (P i) r H ε θ e q τ g stride m := by
  let b := 1 / (D : ℝ)
  let ρ := b ^ 3 / 100
  have pb : 0 < b := by unfold b; positivity
  have pr : 0 < ρ := by unfold ρ; positivity
  have sb : b ≤ 1 := (div_le_one (by positivity : 0 < (D : ℝ))).mpr (by exact_mod_cast pd)
  have sr : ρ ≤ 1 / 100 :=
    div_le_div_of_nonneg_right (pow_le_one₀ pb.le sb) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / ρ))] with g pg large
  have pd' := Nat.mul_pos pg pd
  have fine : 1 / ((g * D : ℕ) : ℝ) ≤ ρ :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ pr).mp (large.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ pd))))
  have slack : 100 * ρ ≤ ((g : ℝ) / ((g * D : ℕ) : ℝ)) ^ 3 := by
    unfold ρ b
    push_cast
    field_simp
    exact le_rfl
  obtain ⟨θ,pt,run⟩ := sampled_runs hr hu ph pe pg pd' fine sr slack
  refine ⟨θ,pt,?_⟩
  filter_upwards [run] with stride tests
  intro κ pk m
  obtain ⟨e,ce,σ,cs,q,cq,τ,ct,all⟩ := tests κ pk
  refine ⟨e,ce,q,cq,τ,ct,?_⟩
  filter_upwards [grow.eventually all,conv.eventually
    (gt_mem_nhds (lt_add_of_pos_right (coefficientAt r) cs.1))] with i board low
  exact board (P i) (three i) ((div_le_iff₀ (by positivity)).mp low.le)

end SquarePacking.WastedSpace.SharpWaste.Gap
