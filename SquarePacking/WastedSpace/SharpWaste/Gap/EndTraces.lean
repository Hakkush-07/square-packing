module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EndWindows
public import SquarePacking.WastedSpace.SharpWaste.Gap.SampledTraces
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceTrim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A cubic phase estimate at advancing ends -/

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

open TraceGrid

/-- A pair of unit complex phases is at distance at most two. Thus
restoring the discarded margins costs at most four times their sum,
even for the full mean. -/
theorem restore_end {β m w : ℝ} {I : Finset ℕ}
    (hy : y ∈ Icc 0 L) (ps : 0 < S) (pb : 0 < b) (px : 0 < x) (nm : 0 ≤ m) (pw : 0 < w)
    (sum : ∑ i ∈ I, Msh.trim i ≤ (256 * S + 1) * b ^ 3 * x ^ 24)
    (paid : (∑ i ∈ I, ∫⁻ z in Msh.returnCore (m + Msh.trim i) w i (i - g),
      ENNReal.ofReal (pairMean (Msh.character β i) (offsetPairs w) z)) ≤
        ENNReal.ofReal (3 * b ^ 3 * x ^ 24)) :
    (∑ i ∈ I, ∫⁻ z in Msh.returnCore m w i (i - g),
      ENNReal.ofReal (pairMean (Msh.character β i) (offsetPairs w) z)) ≤
        ENNReal.ofReal ((7 + 1024 * S) * b ^ 3 * x ^ 24) := by
  have := pair_probability pw
  have full (m : ℝ) (i : ℕ) : Msh.traceValue β 2 m w i (i - g) =
      ∫⁻ z in Msh.returnCore m w i (i - g),
        ENNReal.ofReal (pairMean (Msh.character β i) (offsetPairs w) z) := by
    have unit (z) : ‖Msh.character β i z‖ = 1 := norm_flightCharacter ..
    simp only [traceValue,clippedValue,clippedMean,
      min_eq_right (pairMean_two unit (offsetPairs w) _)]
  have ne (i : ℕ) : 0 ≤ Msh.trim i := ENNReal.toReal_nonneg
  have cost (i : ℕ) := Msh.deeper_trace (β := β) hy (by norm_num : (0 : ℝ) ≤ 2)
    nm pw.le (ne i) i (i - g)
  simp only [full] at cost
  apply (Finset.sum_le_sum fun i (_ : i ∈ I) => cost i).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num) (ne i)),← Finset.mul_sum]
  have cap := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left sum (by norm_num : (0 : ℝ) ≤ 2))
  apply (add_le_add paid (mul_le_mul_right cap _)).trans_eq
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Test all windows deep inside the final run whose starts were absent
at the beginning of the block. The interval difference is computed in
final coordinates. Only the last sampled boundary lacks a two-sided
neighborhood. The final margin is fixed, with no trim or width hypothesis. -/
theorem end_traces {β radius err W pad width D' σ : ℝ}
    {k' : ℕ} {I : Finset ℕ} {U : Set ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (eq : |β| = p)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (hx : 8 ≤ x) (pa : 0 < a) (ps : 0 < S) (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4) (step : |stride * v| = x ^ 12 / (d * a))
    (small : 4 * p ≤ 1 / x ^ 2) (tilt : p * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)))
    (reach : b ≤ radius * a) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (fineStep : 1 ≤ d * a) (history : Msh.history ≤ ENNReal.ofReal (err * x ^ 36))
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24))
    (nw : 0 ≤ width) (mu : MeasurableSet U)
    (tests : ReturnTests f R p q S σ y β D' b err width U)
    (prior : ∀ i ∈ I, ∃ u ∈ Msh.nodes.wholeStarts, u + g = i)
    (last : Msh.nodes.m ∉ I) :
    let m := 50 * b ^ 2 * x ^ 12 / a
    (∑ i ∈ I, ∫⁻ z in Msh.returnCore m (64 * D') i (i - g),
      ENNReal.ofReal (pairMean (Msh.character β i) (offsetPairs (64 * D')) z)) ≤
        ENNReal.ofReal ((7 + 1024 * S) * b ^ 3 * x ^ 24) := by
  intro m₀
  have px : 0 < x := by linarith
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have pos : 0 < D' := by
    obtain ⟨_,_,_,_,_,_,large,_⟩ := tests
    linarith
  have pp : 0 < p := by rw [← eq]; exact shape.1.trans_le shape.2.1
  have cap : p ≤ π := by
    rw [← eq]
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have one : b ≤ 1 := by linarith
  have half : 1 / (d : ℝ) ≤ 1 / 2 :=
    fine.trans ((pow_le_of_le_one pb.le one (by decide : 3 ≠ 0)).trans (by linarith))
  have cost := Msh.total_excess pair px pa ps pb pk pd one fine half pp cap tilt.1 flux
  obtain ⟨sum,excess⟩ := Msh.end_allowance (by positivity) cost prior
  have rows : I ⊆ Msh.nodes.wholeStarts ∪ Msh.gaps := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := prior i hi
    have edge := (Msh.nodes.boundary (i := u + g)).mpr (by
      rw [Msh.nodes.whole_ticks hu g le_rfl]
      exact ⟨(Msh.nodes.whole_block hu).1,dvd_add (Msh.nodes.whole_multiple hu) dvd_rfl⟩)
    exact (Finset.mem_insert.mp edge).resolve_left (fun h => last (h ▸ hi))
  have nm : 0 ≤ m₀ := by unfold m₀; positivity
  have cells := Msh.end_cells (margin := fun i => m₀ + Msh.trim i) pair hy px pa ps pb pk pd
    len sb pos window rows (fun _ _ => add_nonneg nm ENNReal.toReal_nonneg) sum excess
  apply Msh.restore_end hy ps pb px nm (by positivity : 0 < 64 * D') sum
  apply Msh.sampled_traces ready shape eq hl hs hy board test hx pa ps pd pg
    len sb step small tilt reach window fineStep history nw mu tests rows cells
  obtain ⟨n,hn,lo,up⟩ := tail_ticks pd pb len sb fine
  have pn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    simp only [Nat.cast_zero,zero_div] at lo
    exact (not_lt.mpr (by positivity)) lo)
  have scale : 0 < x ^ 12 / a := by positivity
  have time : (n : ℝ) * |stride * v| = n / (d : ℝ) * (x ^ 12 / a) := by
    rw [step]
    ring
  rw [mul_div_assoc] at window
  have gap : 16 * D' < (n : ℝ) * |stride * v| / 4 := by
    rw [time]
    linarith only [mul_lt_mul_of_pos_right lo scale,window]
  intro i hi
  obtain ⟨u,hu,endpt⟩ := prior i hi
  have nt : 0 ≤ Msh.trim i := ENNReal.toReal_nonneg
  let m := 50 * b ^ 2 * x ^ 12 / a + Msh.trim i
  have base : 64 * D' ≤ m := by
    unfold m
    rw [mul_div_assoc]
    linarith only [window,pos,nt]
  refine ⟨u,hu,endpt,i-n,by omega,by omega,by rwa [show i - (i - n) = n by omega],
    m,base,?_,fun _ hz => hz.1⟩
  apply (excess i hi n hn).trans_lt
  rw [← ENNReal.ofReal_add nt (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by linarith only [base,pos] : 0 < m - 32 * D')).mpr
  unfold m
  rw [mul_div_assoc (16 * _) (x ^ 12),mul_div_assoc (50 * _) (x ^ 12)]
  linarith only [mul_le_mul_of_nonneg_right up scale.le,window,pos]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
