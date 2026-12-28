module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceWidth
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace scales and the cost of the first observation -/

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

/-- The sampling and tilt bounds leave room for the end boxes on the
averaging scale. The block is shorter than the radius of a flight test. -/
theorem trace_size {β D' radius : ℝ} (hx : 8 ≤ x) (pa : 0 < a) (pd : 0 < d)
    (pb : 0 < b) (sb : b ≤ 1 / 4) (len : b = g / (d : ℝ))
    (step : |stride * v| = x ^ 12 / (d * a)) (small : 4 * |β| ≤ 1 / x ^ 2)
    (tilt : |β| * x ^ 6 ≤ 2 * √(2 * a)) (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (reach : b ≤ radius * a) :
    196 * |β| ≤ 1 ∧ β ^ 2 * D' ≤ 1 ∧
      g * |stride * v| ≤ radius * x ^ 12 ∧ 16 * D' < g * |stride * v| / 4 := by
  have px : 0 < x := by linarith
  have time : g * |stride * v| = b * x ^ 12 / a := by rw [step,len]; field_simp
  rw [time]
  refine ⟨?_,?_,?_,?_⟩
  · have large : 49 ≤ x ^ 2 := by nlinarith
    linarith only [(le_div_iff₀ (sq_pos_of_pos px)).mp small,
      mul_le_mul_of_nonneg_right large (abs_nonneg β)]
  · have sq : β ^ 2 * x ^ 12 ≤ 8 * a := by
      have h := pow_le_pow_left₀ (by positivity) tilt 2
      rw [mul_pow,sq_abs] at h
      linarith only [h,sq_sqrt (by positivity : 0 ≤ 2 * a)]
    apply le_of_mul_le_mul_right _ pa
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ pa).mp window) (sq_nonneg β),
      mul_le_mul_of_nonneg_right sq (sq_nonneg b),pa,
      mul_le_mul_of_nonneg_right (pow_le_one₀ pb.le (by linarith : b ≤ 1) (n := 2)) pa.le]
  · rw [div_le_iff₀ pa]
    linarith only [mul_le_mul_of_nonneg_right reach (pow_nonneg px.le 12)]
  · have thin : 2 * b ^ 2 < b := by nlinarith
    have lt := window.trans_lt (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right thin (by positivity : 0 < x ^ 12)) pa)
    linarith only [lt]

variable {β m w : ℝ}

/-- One section costs little by its measured width, independently of
the trace. In particular no box before the first observation is needed. -/
theorem single_trace (hx : 1 ≤ x) (pb : 0 < b) (ne : 0 ≤ η) (nat : 0 ≤ τ)
    (se : η ≤ b) (st : τ ≤ b) (nm : 0 ≤ m) (nw : 0 ≤ w)
    {i : ℕ} (hi : i ≤ Msh.nodes.m) (j : ℕ) (β : ℝ) :
    Msh.traceValue β (b ^ 2) m w i j ≤ ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  have px := zero_lt_one.trans_le hx
  have sub : Msh.returnCore m w i j ⊆ (Msh.intervals i).run side := fun _ hz =>
    (Msh.core_sub nm nw i j hz).1
  have width := (measure_mono sub).trans (((Msh.matched i hi).1 side).1.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (((Msh.retained i).2.2.1 side).2)) le_rfl))
  have amount : volume (Msh.returnCore m w i j) ≤ ENNReal.ofReal (3 * b * x ^ 24) := by
    apply width.trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_right se (pow_nonneg px.le 24),
      mul_le_mul st (pow_le_pow_right₀ hx (by decide : 12 ≤ 24)) (by positivity) pb.le]
  apply le_trans _ ((mul_le_mul_right amount (ENNReal.ofReal (b ^ 2))).trans_eq ?_)
  · rw [← setLIntegral_const]
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_left ..)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem omit_first (hx : 1 ≤ x) (pb : 0 < b) (ne : 0 ≤ η) (nat : 0 ≤ τ)
    (se : η ≤ b) (st : τ ≤ b) (nm : 0 ≤ m) (nw : 0 ≤ w)
    (I : Finset ℕ) (j : ℕ) (β : ℝ) :
    (∑ i ∈ I, Msh.traceValue β (b ^ 2) m w i (i+j)) ≤
      (∑ i ∈ I.erase 0, Msh.traceValue β (b ^ 2) m w i (i+j)) +
        ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  by_cases mem : 0 ∈ I
  · rw [← Finset.sum_erase_add _ _ mem]
    exact add_le_add le_rfl (Msh.single_trace hx pb ne nat se st nm nw (Nat.zero_le _) _ β)
  rw [Finset.erase_eq_of_notMem mem]
  exact le_self_add

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
