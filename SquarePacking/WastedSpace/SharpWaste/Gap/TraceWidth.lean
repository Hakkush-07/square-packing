module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossWidth
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnCore
public import SquarePacking.WastedSpace.SharpWaste.Gap.CorePrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.SweptPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width of the rectangles selected by returning windows -/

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

variable {I : Finset ℕ} {m w : ℝ} {j : ℕ}

theorem return_domain (hy : y ∈ Icc 0 L) (nm : 0 ≤ m) (nw : 0 ≤ w) (i j : ℕ) :
    Msh.returnCore m w i j ⊆ Icc 0 L := by
  intro z hz
  have h := (Msh.core_sub nm nw i j hz).1
  cases side
  · exact Icc_subset_Icc le_rfl hy.2 ((Msh.intervals i).below h)
  exact Icc_subset_Icc hy.1 le_rfl ((Msh.intervals i).above h)

/-- The high width that can be lost at the ends is bounded for the
entire family. This also covers a single arbitrarily large reset. -/
theorem exit_sum (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p) (small : p ≤ π)
    (tilt : √(2 * a) / 2 ≤ p * x ^ 6) (pg : 0 < g) (pb : 0 < b) (sb : b ≤ 1)
    (flux : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24))
    (kind : (I ⊆ Msh.nodes.wholeStarts ∧ j = g) ∨ (I ⊆ Msh.gaps ∧ j ≤ 1 + g)) :
    (∑ i ∈ I, volume ((Msh.intervals i).run side \ Msh.blockRun i j)) ≤
      ENNReal.ofReal ((128 * S + 1) * x ^ 24) := by
  let T := a / x ^ 12 * (S * x ^ 24)
  have mass : ENNReal.ofReal (1 - cos p) *
      (∑ i ∈ I, volume ((Msh.intervals i).run side \ Msh.blockRun i j)) ≤
      ENNReal.ofReal (T + b ^ 3 * T) + ENNReal.ofReal (1 - cos p) *
        (g * ∫⁻ t, lineFlux (returnVelocity P δ) t) := by
    rcases kind with ⟨sub,rfl⟩|⟨sub,len⟩
    · exact (mul_le_mul_right (Finset.sum_le_sum fun i _ => Msh.exit_width pair i) _).trans
        (Msh.total_withdrawals pair pg sub)
    have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
    exact (Msh.gap_span_width pair sub len).trans (add_le_add le_rfl
      (mul_le_mul_right (le_mul_of_one_le_left zero_le fg) _))
  have pt : 0 < T := by unfold T; positivity
  have cost : T + b ^ 3 * T ≤ 8 * 1 ^ 3 * T := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ pb.le sb (n := 3)) pt.le,pt]
  have bound := withdrawal_scale pa px ps (by norm_num : (0 : ℝ) < 1) pp small tilt
    (mass.trans (add_le_add (ENNReal.ofReal_le_ofReal cost) le_rfl))
    (by simpa only [one_pow,one_mul] using flux)
  simpa only [one_pow,mul_one] using bound

/-- A uniform width bound, including the enlargement at the two ends
of both intervals. No lower bound on the width of a component is used. -/
theorem return_cells {margin : ℕ → ℝ} (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (px : 0 < x) (pa : 0 < a) (ps : 0 < S)
    (pp : 0 < p) (small : p ≤ π) (tilt : √(2 * a) / 2 ≤ p * x ^ 6)
    (pg : 0 < g) (pk : 0 < stride) (pd : 0 < d)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1) (nm : ∀ i ∈ I, 0 ≤ margin i)
    {D' : ℝ} (pos : 0 < D') (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (flux : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24))
    (kind : (I ⊆ Msh.nodes.wholeStarts ∧ j = g) ∨ (I ⊆ Msh.gaps ∧ j ≤ 1 + g)) :
    let T := fun i => Msh.returnCore (margin i) (64 * D') i (i + j)
    (∑ k ∈ selected L D' I T, volume (cell D' k.2)) ≤
      ENNReal.ofReal ((144 * S + 1) * x ^ 24) := by
  intro T
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have sub : I ⊆ Msh.nodes.wholeStarts ∪ Msh.gaps := by
    rcases kind with h|h
    · exact h.1.trans Finset.subset_union_left
    exact h.1.trans Finset.subset_union_right
  have count : (I.card : ℝ) ≤ Msh.nodes.coarse.m := by
    have small := (Finset.card_le_card (sub.trans Msh.nodes.coarse_starts.symm.subset)).trans
      Finset.card_image_le
    exact Nat.cast_le.mpr (small.trans_eq (Finset.card_range _))
  have edge : (I.card : ℝ) * (128 * D') ≤ 16 * S * x ^ 24 := by
    have size := coarse_width Msh.nodes pa pb px pd len window (Msh.fine_count px pk pd)
    linarith only [mul_le_mul_of_nonneg_right count pos.le,size,
      mul_le_mul_of_nonneg_right sb (by positivity : 0 ≤ S * x ^ 24)]
  have board (i) : (Msh.intervals i).run side ⊆ Icc 0 L := by
    cases side
    · exact (Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl)
  have raw := TraceGrid.width (L := L) (I := I) (T := T)
    (V := fun i => Msh.blockRun i j) pos
    (fun i hi => Msh.core_sub (nm i hi) (by positivity : 0 ≤ 64 * D') i (i + j))
    (fun i _ => (Msh.intervals i).interval side)
    (fun i _ => ⟨bddBelow_Icc.mono (board i),bddAbove_Icc.mono (board i)⟩)
    (fun i _ => (Msh.intervals (i+j)).pull_interval pair _ _ side)
    (fun i _ => (Msh.intervals (i+j)).pull_bounds pair hy _ _ side)
  apply (raw.trans (add_le_add (Msh.exit_sum pair px pa ps pp small tilt pg pb sb flux kind)
    le_rfl)).trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [edge])

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
