module

public import SquarePacking.SquareCovering.Sharp.ShortField
public import SquarePacking.SquareCovering.Sharp.RetainedGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform width for the signed return from the perpendicular long grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α K C : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

theorem Selected.section {x H E Z : ℝ} {D : ℝ → ℝ} {G : Finset ℤ}
    {Y : Batch (1 / x ^ 24) N} (sel : Selected F S I σ (x ^ 8) α (1 / x ^ 24) T)
    (schedule : CoverSchedule F r (x ^ 8) Y S)
    (pieces : Pieces Finset.univ (ribbons F σ P K) (tasks P) .vertical K)
    (start : s ≤ 0) (stop : L ≤ r) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (cv : ContDiff ℝ 1 (TransportDirection.vertical.sectionVelocity (speed t L δ)))
    (hx : 110 ≤ x) (ha : 0 < α) (small : C / (α * 10 ^ 2) ≤ x)
    (nk : 0 ≤ K) (nz : 0 ≤ Z)
    (ret : RetainedGrid F r x C G) (grid : GridCover F r (x ^ 8) Z G)
    (budget : TransportBound t L δ H .vertical F r D) (mass : (∫ t, D t) ≤ E) :
    Spans.SectionBound Finset.univ (ribbons F σ P K) (tasks P)
      ((Z + 2 * (3 * x ^ 8 + 2 * E)) * K) := by
  let B := 3 * x ^ 8 + 2 * E
  have ne := (integral_nonneg budget.nonneg).trans mass
  have nb : 0 ≤ B := by unfold B; positivity
  apply pieces.section_bound nk (by positivity)
  intro u
  have active (i : ↥I) (live : trace (ribbons F σ P K i) (tasks P i) u ≠ 0) :
      u ∈ Icc i.val.piece.born i.val.stop := by
    have h := (pieces.data i (Finset.mem_univ _)).time
      (show u ∈ Icc (tasks P i).first (tasks P i).last from by
        by_contra h
        exact live (indicator_of_notMem h _))
    exact ⟨h.1.le, h.2.le⟩
  have reach (i : ↥I) (h : u ∈ Icc i.val.piece.born i.val.stop) : u ∈ Icc s r := by
    rw [← schedule.start, ← schedule.stop]
    refine ⟨le_trans ?_ h.1, h.2.trans (schedule.data.horizon _ (sel.mem i))⟩
    rcases schedule.data.birth _ (sel.mem i) with init|born
    · exact (Y.start.2.2 _ init).symm.le
    exact born.1
  by_cases ht : u ∈ Icc s r
  case neg =>
    exact ⟨∅, by simp, fun i _ h => (ht (reach i (active i h))).elim⟩
  obtain ⟨V, _, size, keep⟩ := grid u ht
  refine ⟨V ∪ (Icc (-B) 0 ∪ Icc L (L + B)), ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add size (measure_union_le ..)).trans
    rw [Real.volume_Icc, Real.volume_Icc, zero_sub, neg_neg, add_sub_cancel_left,
      ← ENNReal.ofReal_add nb nb, ← ENNReal.ofReal_add nz (by positivity), two_mul]
  intro i _ live y hy
  have hy' : y ∈ Icc (F.position u i.val.piece.left) (F.position u i.val.piece.right) :=
    ⟨hy.1.le, hy.2.le⟩
  by_cases board : y ∈ Icc 0 L
  · left
    by_contra out
    obtain ⟨j, hj⟩ := keep y board out
    apply disjoint_left.mp (sel.separate schedule start stop hx ha small
      (ret _ j.property) i u) hy'
    have left := (F.strictMono_position u).monotone hj.1
    have right := (F.strictMono_position u).monotone hj.2
    rw [F.position_label (y, u)] at left right
    exact ⟨left, right⟩
  right
  obtain ⟨z, box, _, hit, _⟩ := sel.anchor i
  have d := (schedule.fit.width (schedule.data.active _ (sel.mem i)) (active i live)).2
  have zh : z.2 ∈ Icc s r := ⟨start.trans box.2.1, box.2.2.trans stop⟩
  have b (v) (hv : v ∈ Icc s r) (l) := abs_le.mp ((budget.shift hp hs cv hv l).trans mass)
  have lo := b u ht i.val.piece.right
  have lo' := b _ zh i.val.piece.right
  have hi := b u ht i.val.piece.left
  have hi' := b _ zh i.val.piece.left
  have bd : y ∈ Icc (-B) (L + B) := by
    unfold B
    constructor <;> linarith only [lo.1, lo'.2, hi.2, hi'.1, hy'.1, hy'.2, box.1.1,
      box.1.2, hit.2.1, hit.2.2, d]
  rcases le_total y 0 with h|h
  · exact .inl ⟨bd.1, h⟩
  exact .inr ⟨le_of_not_ge fun u => board ⟨h,u⟩, bd.2⟩

end SquarePacking.SquareCovering.Sharp
