module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variable margins for the backward tests -/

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

/-- Increasing the required margin by r costs at most r at each
end, regardless of the length of the interval or the window. -/
theorem deeper_trace (hy : y ∈ Icc 0 L) {m w r' β clip : ℝ} (nc : 0 ≤ clip)
    (nm : 0 ≤ m) (nw : 0 ≤ w) (nr : 0 ≤ r') (i j : ℕ) :
    Msh.traceValue β clip m w i j ≤ Msh.traceValue β clip (m + r') w i j +
      ENNReal.ofReal clip * ENNReal.ofReal (2 * r') := by
  let I := (Msh.intervals i).run side
  have bound : I ⊆ Icc 0 L := by
    unfold I
    cases side
    · exact (Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl)
  have ord : OrdConnected I := (Msh.intervals i).interval side
  let A := Icc (sInf I + m) (sInf I + m + r') ∪ Icc (sSup I - w - m - r') (sSup I - w - m)
  have vol : volume A ≤ ENNReal.ofReal (2 * r') := by
    apply (measure_union_le ..).trans
    rw [Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_sub_cancel,
      ← ENNReal.ofReal_add nr nr,two_mul]
  have sub : Msh.returnCore m w i j ⊆ Msh.returnCore (m + r') w i j ∪ A := by
    rintro z ⟨whole,exit⟩
    have left : z - m ∈ I := whole ⟨le_rfl,by linarith⟩
    have right : z + w + m ∈ I := whole ⟨by linarith,le_rfl⟩
    by_cases wide : z - (m + r') ≤ sInf I
    · exact Or.inr (Or.inl ⟨by linarith [csInf_le (bddBelow_Icc.mono bound) left],by linarith⟩)
    by_cases high : sSup I ≤ z + w + (m + r')
    · exact Or.inr (Or.inr ⟨by linarith,by linarith [le_csSup (bddAbove_Icc.mono bound) right]⟩)
    have ne : I.Nonempty := ⟨_,left⟩
    obtain ⟨u,hu,low⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf I < z - (m + r'))
    obtain ⟨v,hv,up⟩ := exists_lt_of_lt_csSup ne (lt_of_not_ge high)
    exact Or.inl ⟨(Icc_subset_Icc low.le up.le).trans (ord.out hu hv),exit⟩
  unfold traceValue clippedValue
  apply ((lintegral_mono_set sub).trans (lintegral_union_le ..)).trans
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_right vol _)
  rw [← setLIntegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (clippedMean_bounds _ _ nc z).2

/-- Variable additional margins are paid for by their sum. In
particular one large exceptional step does not enlarge every buffer. -/
theorem restore_margins (hy : y ∈ Icc 0 L) (px : 0 < x) (pb : 0 < b)
    {m w β : ℝ} (nm : 0 ≤ m) (nw : 0 ≤ w) {I : Finset ℕ} {extra : ℕ → ℝ} {j : ℕ}
    (ne : ∀ i ∈ I, 0 ≤ extra i) (total : ∑ i ∈ I, extra i ≤ b * x ^ 24)
    (paid : (∑ i ∈ I, Msh.traceValue β (b ^ 2) (m + extra i) w i (i + j)) ≤
      ENNReal.ofReal (3 * b ^ 3 * x ^ 24)) :
    (∑ i ∈ I, Msh.traceValue β (b ^ 2) m w i (i + j)) ≤
      ENNReal.ofReal (5 * b ^ 3 * x ^ 24) := by
  apply (Finset.sum_le_sum (s := I) (fun i hi =>
    Msh.deeper_trace (β := β) hy (sq_nonneg b) nm nw (ne i hi) i (i + j))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (by norm_num) (ne i hi)),
    ← Finset.mul_sum]
  have cap := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left total (by norm_num : (0 : ℝ) ≤ 2))
  apply (add_le_add paid (mul_le_mul_right cap _)).trans_eq
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
