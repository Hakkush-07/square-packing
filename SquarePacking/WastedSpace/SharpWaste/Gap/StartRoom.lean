module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshDelay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width and error tests for whole block starts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

/-- A start outside the short list has enough width for a full window.
The observed width is allowed to differ from the true one by the entire
snapshot tolerance. -/
theorem start_room {w : ℝ} (px : 0 < x) (pa : 0 < a) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pb : 0 < b) (sb : b ≤ 1 / 128)
    (time : τ ∈ Icc 0 (b ^ 3 / a)) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (duration : t = 2 * b) {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts)
    (long : Msh.nodes.node i / g ∉ Msh.brief) :
    ENNReal.ofReal w ≤ volume ((Msh.intervals i).run side) := by
  obtain ⟨tick,first⟩ := Finset.mem_filter.mp hi
  obtain ⟨idx,step⟩ := Finset.mem_filter.mp tick
  obtain ⟨j,hj,_,k,hk,eq⟩ := mem_starts.mp step
  have pg := lt_of_le_of_lt (Nat.zero_le k) hk
  have div : Msh.nodes.node i / g = j := by
    rw [← eq,Nat.mul_comm j,Nat.mul_add_div pg,Nat.div_eq_of_lt hk,Nat.add_zero]
  have node : Msh.nodes.node i = g * j := by rw [← first,NodeChain.origin,div]
  have height : Msh.heights i = Msh.base + j * (g * (stride * v)) := by
    unfold heights NodeChain.heights
    rw [node,Nat.cast_mul]
    ring
  let D := spanWidth P (axis false) (f false).flow p y side (Msh.heights i)
  have observed : 2 * b ≤ (1 - cos p) * D := by
    unfold D
    rw [height,← duration]
    exact (Msh.sample j (Finset.mem_range.mpr hj)).2 (div ▸ long)
  have nd : 0 ≤ D := by
    by_contra! neg
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one p)) neg.le,
      observed,pb]
  have width : b * x ^ 12 / (2 * a) ≤ D := by
    have h := observed.trans (mul_le_mul_of_nonneg_right (high_rate px pa pp tilt) nd)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  have room : 2 * b ^ 2 * x ^ 12 / a + τ * x ^ 12 ≤ b * x ^ 12 / (2 * a) := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right time.2 (by positivity))).trans
    field_simp
    nlinarith [pow_le_pow_left₀ pb.le sb 2]
  have nt := time.1
  have fit := (Msh.matched i (Finset.mem_range.mp idx).le).1 side
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (τ * x ^ 12))
    ENNReal.ofReal_ne_top).mp
  apply le_trans _ fit.2
  apply (add_le_add (ENNReal.ofReal_le_ofReal window) le_rfl).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (room.trans width)

theorem brief_time (px : 0 < x) (pa : 0 < a) (pb : 0 < b)
    (duration : t = 2 * b) (shorter : short ≤ b)
    (span : u - l ≤ (S + 1) * x ^ 24) (step : |stride * v| = x ^ 12 / (d * a))
    (len : b = g / (d : ℝ)) :
    b * Msh.brief.card ≤ (4 * S + 6) * b * (a * x ^ 12) := by
  have distance : g * |stride * v| = b * x ^ 12 / a := by
    rw [step,len,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have bound := Msh.short_bound
  rw [distance] at bound
  have aux : t * (u - l) ≤ 2 * b * ((S + 1) * x ^ 24) := by
    rw [duration]
    exact mul_le_mul_of_nonneg_left span (by positivity)
  have pay := (mul_le_mul_of_nonneg_right (bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add aux
      (mul_le_mul_of_nonneg_right shorter (by positivity))) (by norm_num))) pa.le)
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ pa.ne'] at pay
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x ^ 12)).mp
  linarith only [pay]

/-- Rejecting a whole block for a single large error still costs only
quadratic total time. The error budget is shared by all subintervals. -/
theorem expensive_time (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pb : 0 < b)
    (pg : 0 < g) (pk : 0 < stride) (pd : 0 < d) (sb : b ≤ 1)
    (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2)
    (flow : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24))
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts)
    (big : ∀ i ∈ I, ENNReal.ofReal (b ^ 2 / 128) ≤ Msh.blockError i) :
    b * I.card ≤ (2048 * S + 512) * b ^ 2 * (a * x ^ 12) := by
  have bound := Msh.total_block_error pair px pa ps pb pg pk pd sb fine half
  have cost := (Finset.sum_le_sum (s := I) big).trans
    ((Finset.sum_le_sum_of_subset sub).trans (bound.trans (add_le_add le_rfl
      ((mul_le_mul_left (ENNReal.ofReal_le_ofReal (high_rate px pa pp tilt)) _).trans
        (mul_le_mul_right flow _)))))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at cost
  rw [show a / x ^ 12 * (2 * S * x ^ 24) = 2 * S * (a * x ^ 12) by field_simp,
    show 4 * a / x ^ 12 * (b ^ 3 * x ^ 24) = 4 * b ^ 3 * (a * x ^ 12) by field_simp] at cost
  apply (mul_le_mul_iff_right₀ pb).mp
  linarith only [cost]


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
