module

public import SquarePacking.WastedSpace.Transition.SlitWindows
public import SquarePacking.WastedSpace.Transition.MatchedBudget
import Mathlib.Tactic.Linarith

/-! # Paying the six costs with one profile per window -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging

variable {α : Type} [Fintype α] {n : ℕ} {L δ ρ η κ m ε T e K μ : ℝ}
    {P : Packing (Fin n) L L} {Q : α → Tube P.pinwheelCompletion δ}
    {R : α → Work} {long full : α → Bool}

private theorem tail_split {Q : Tube P.pinwheelCompletion δ} {R : Work}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (b : Q.Basic) (s : Q.slope = 0) (id' : Q.transform = id)
    (l : R.first ≤ -2) (r : L + 2 ≤ R.last) (μ : ℝ) :
    eVariationOn (fun t => cut μ (Q.clipped R t)) univ ≤
      eVariationOn ((trim Q false μ).value R) (Icc R.first R.last) := by
  have eq : Q.value R = Q.clipped R := by unfold Tube.value Charging.profile; rw [id']; rfl
  have zero (t : ℝ) (out : t ≤ -2 ∨ L + 2 ≤ t) : Q.clipped R t = 0 := by
    rw [Tube.clipped,Tube.patched_zero hl hp hs out,s,sub_zero,abs_zero,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg b.floor b.weight.pos.le))]
  have lr : R.first ≤ R.last := by linarith
  have same : Q.clipped R ∘ stopTime R.first R.last = Q.clipped R := by
    funext t
    simp only [Function.comp_apply]
    rcases lt_or_ge t R.first with h | h
    · rw [stopTime,max_eq_left ((min_le_right ..).trans h.le),zero _ (.inl l),
        zero t (.inl (h.le.trans l))]
    rcases le_or_gt t R.last with k | k
    · rw [stopTime_eq ⟨h,k⟩]
    rw [stopTime,min_eq_left k.le,max_eq_right lr,zero _ (.inr r),zero t (.inr (r.trans k.le))]
  change eVariationOn (cut μ ∘ Q.clipped R) univ ≤ eVariationOn (cut μ ∘ Q.value R) _
  rw [eq]
  simpa only [Function.comp_assoc,same] using stop_variation lr (cut μ ∘ Q.clipped R)

/-- A full long window pays both variations, a tail pays just the upper
one, and a short piece pays its own trimmed variation and endpoint jumps. -/
theorem reduced_bound (S : Charging.Selection Q R long L m ε T K e)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (nm : 0 ≤ μ) (sub : ∀ i, full i = true → long i = true)
    {ν : α → Measure ℝ} (law : ∀ i, TimeMeasure ((trimmed Q long μ i).value (R i))
      (R i).first (R i).last (ν i)) :
    reducedSix (trimmed Q long μ) R long full T μ ν ≤
      ENNReal.ofReal ((1 + ε) / m) * (∑ i, (trimmed Q full μ i).total (R i)) +
      ∑ i, if long i then 0 else ∑ b, (Q i).jump (R i) b := by
  have hm := S.mass
  have hε := S.error
  let F := trimmed Q long μ
  have parts : reducedSix F R long full T μ ν =
      (along F .vertical (low F R full T μ) + along F .horizontal (low F R full T μ)) +
      (along F .vertical (high F R long T μ) + along F .horizontal (high F R long T μ)) +
      (along F .vertical (moving F R long ν) + along F .horizontal (moving F R long ν)) := by
    simp only [reducedSix,baseCost,peakCost,returnCost,across,add_assoc]
  rw [parts,both,both,both,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨_,_,r⟩ := ready i
  have eq : ENNReal.ofReal ((1 + ε) / m) * (trimmed Q full μ i).total (R i) =
      variation ((1 + ε) / m * (Q i).M) ((trimmed Q full μ i).value (R i))
        (R i).first (R i).last := by
    rw [Tube.total,variation,variation,ENNReal.ofReal_mul (by positivity),mul_assoc]
    rfl
  rw [eq]
  cases g : long i with
  | true =>
    obtain ⟨s,id',l,u,wt⟩ := S.retained i g
    have w := width_ratio (w := T) hm hε wt (by nlinarith [S.scale])
    cases f : full i
    · simp only [low,high,moving,g,f,Bool.false_eq_true,↓reduceIte,zero_add,add_zero,
        F,trimmed,variation]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal w) (tail_split hl hp hs r.toBasic s id' l u μ)
    simp only [low,high,moving,g,f,↓reduceIte,add_zero,← mul_add,F,trimmed,variation]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal w)
      (Tube.long_split hl hp hs r.toBasic s id' l u μ).le
  | false =>
    have f : full i = false := Bool.eq_false_iff.mpr fun a =>
      Bool.false_ne_true (g.symm.trans (sub i a))
    obtain ⟨l,wt,bd⟩ := S.widths i g
    simp only [low,high,moving,g,f,Bool.false_eq_true,↓reduceIte,zero_add,F,trimmed]
    have law' := law i
    rw [trimmed,g] at law'
    exact add_le_add (Tube.interior_bound r.timeOrder law' fun t ht =>
      width_ratio hm hε wt (bd t ht)) (Finset.sum_le_sum fun b _ => trim_jump r nm false b)

end SquarePacking.WastedSpace.Transition
