module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceWidth
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceAllowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A short backward test for advancing windows -/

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

/-- Take the first integer number of ticks strictly longer than two
window units. The rounding error is at most one fine tick. -/
theorem tail_ticks {g d : ℕ} {b : ℝ} (pd : 0 < d) (pb : 0 < b)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4) (fine : 1 / (d : ℝ) ≤ b ^ 3) :
    ∃ n ≤ g, 2 * b ^ 2 < n / (d : ℝ) ∧ n / (d : ℝ) ≤ 3 * b ^ 2 := by
  let n := ⌊2 * b ^ 2 * d⌋₊ + 1
  have pos : 0 < (d : ℝ) := by positivity
  have lo : 2 * b ^ 2 < n / (d : ℝ) := by
    rw [lt_div_iff₀ pos]
    simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2 * b ^ 2 * d)
  have hi : n / (d : ℝ) ≤ 3 * b ^ 2 := by
    have cap : 1 / (d : ℝ) ≤ b ^ 2 := fine.trans
      (pow_le_pow_of_le_one pb.le (by linarith) (by decide : 2 ≤ 3))
    rw [div_le_iff₀ pos]
    unfold n
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ 2 * b ^ 2 * d by positivity),(div_le_iff₀ pos).mp cap]
  have bound : n / (d : ℝ) ≤ g / (d : ℝ) := by rw [← len]; nlinarith
  exact ⟨n,Nat.cast_le.mp ((div_le_div_iff_of_pos_right pos).mp bound),lo,hi⟩

/-- For the newly high part of the last interval, the incoming width
already pays for the selected columns, up to their rounded ends. -/
theorem end_cells {D' : ℝ} {I : Finset ℕ} {margin : ℕ → ℝ}
    (pair : TransversePair (f true).flow (f false).flow) (hy : y ∈ Icc 0 L)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pb : 0 < b)
    (pk : 0 < stride) (pd : 0 < d) (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4)
    (pos : 0 < D') (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (rows : I ⊆ Msh.nodes.wholeStarts ∪ Msh.gaps)
    (nm : ∀ i ∈ I, 0 ≤ margin i)
    (sum : ∑ i ∈ I, Msh.trim i ≤ (256 * S + 1) * b ^ 3 * x ^ 24)
    (tails : ∀ i ∈ I, ∀ n ≤ g, Msh.incoming (i - n) i ≤
      ENNReal.ofReal (Msh.trim i) + ENNReal.ofReal (16 * (n / (d : ℝ)) * x ^ 12 / a)) :
    let T := fun i => Msh.returnCore (margin i) (64 * D') i (i - g)
    (∑ k ∈ selected L D' I T, volume (cell D' k.2)) ≤
      ENNReal.ofReal ((144 * S + 1) * x ^ 24) := by
  intro T
  have one : b ≤ 1 := by linarith
  have count : (I.card : ℝ) ≤ Msh.nodes.coarse.m := by
    have small := (Finset.card_le_card (rows.trans Msh.nodes.coarse_starts.symm.subset)).trans
      Finset.card_image_le
    exact Nat.cast_le.mpr (small.trans_eq (Finset.card_range _))
  have fine := Msh.fine_count px pk pd
  have edge : (I.card : ℝ) * (128 * D') ≤ 16 * S * x ^ 24 := by
    have size := coarse_width Msh.nodes pa pb px pd len window fine
    linarith only [mul_le_mul_of_nonneg_right count pos.le,size,
      mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ S * x ^ 24)]
  have total : (I.card : ℝ) * b ≤ 4 * a * S * x ^ 12 := by
    have sz : (Msh.nodes.coarse.m : ℝ) * g ≤ 2 * Msh.nodes.m :=
      by exact_mod_cast Msh.nodes.coarse_size
    rw [len,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [sz,fine,mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α := ℝ) g)]
  let w := 16 * b * x ^ 12 / a
  have core : (I.card : ℝ) * w ≤ 64 * S * x ^ 24 := by
    unfold w
    rw [← mul_div_assoc,div_le_iff₀ pa]
    linarith only [mul_le_mul_of_nonneg_right total (pow_nonneg px.le 12)]
  let A := fun i => (Msh.intervals i).run side
  let V := fun i => (Msh.intervals (i - g)).pull (f true).flow (f false).flow
    (Msh.labelsAt i) (Msh.labelsAt (i - g)) side
  have board (i) : A i ⊆ Icc 0 L := by
    cases side
    · exact (Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl)
  have raw := TraceGrid.width (L := L) (I := I) (T := T) (U := A) (V := V) pos
    (fun i hi => Msh.core_sub (nm i hi) (by positivity : 0 ≤ 64 * D') i (i - g))
    (fun i _ => (Msh.intervals i).interval side)
    (fun i _ => ⟨bddBelow_Icc.mono (board i),bddAbove_Icc.mono (board i)⟩)
    (fun i _ => (Msh.intervals (i - g)).pull_interval pair _ _ side)
    (fun i _ => (Msh.intervals (i - g)).pull_bounds pair hy _ _ side)
  have pay (i) (hi : i ∈ I) :
      volume (A i \ V i) ≤ ENNReal.ofReal (Msh.trim i) + ENNReal.ofReal w := by
    apply (Msh.incoming_width pair (Nat.sub_le i g)).trans
    simpa only [w,← len] using tails i hi g le_rfl
  apply (raw.trans (add_le_add (Finset.sum_le_sum pay) le_rfl)).trans
  have nn (i) (_ : i ∈ I) : 0 ≤ Msh.trim i := ENNReal.toReal_nonneg
  have ns := Finset.sum_nonneg nn
  have nw : 0 ≤ w := by unfold w; positivity
  rw [Finset.sum_add_distrib,← ENNReal.ofReal_sum_of_nonneg nn,
    Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add ns (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have small := (pow_le_of_le_one pb.le one (by decide : 3 ≠ 0)).trans sb
  linarith only [core,edge,sum,pow_nonneg px.le 24,
    mul_le_mul_of_nonneg_right small (show 0 ≤ (256 * S + 1) * x ^ 24 by positivity)]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
