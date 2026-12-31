module

public import SquarePacking.SquareCovering.Sharp.SampleBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose both spans by a single use of the column estimate -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable {E Z Y α M e : ℝ} {V : Set ℝ}

/-- V can be the union of the two exceptional sets from regular_rows,
at the two flatness tolerances required by the short and the joint estimates. -/
theorem sample_choice (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (cv : ContDiff ℝ 1 (TransportDirection.horizontal.sectionVelocity (speed t L δ)))
    (sub : Icc (-10 : ℝ) (L + 10) ⊆ Icc s r) (ha : a ∈ Icc 0 L)
    (out : ∀ j, OuterEnd t L (ends j) j)
    (budget : TransportBound t L δ H .horizontal F r D) (cost : (∫ y, D y) ≤ E)
    (nh : 0 ≤ H) (sh : H ≤ 1 / 2) (pk : 0 < K) (sk : K ≤ 1 / 2)
    (pp : 0 < p) (room : p + 2 * E < J) (ph : 0 < η) (small : B ≤ p)
    (grid : GridCover F r W Z I) (nz : 0 ≤ Z) (ny : 0 ≤ Y) (bad : volume V ≤ ENNReal.ofReal Y)
    {β : ℝ} (good : ∀ y ∈ Icc 0 L, y ∉ V → D (F.label (y, a)) ≤ H ∧
      (∀ u ∈ Icc (-10) (L + 10), horizontalFlat (complete t L) 10 e α (u, move F a u y)) ∧
      (∀ u ∈ Icc (-10) (L + 10), horizontalFlat (complete t L) M e β (u, move F a u y)) ∧
      ∀ z, |z - y| = p → ∀ u ∈ Icc (-10) (L + 10),
        |(move F a u z - move F a u y) - (z - y)| ≤ B)
    (choose : ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal (rowLoss Y Z E K) →
      ∃ S : Set ℝ, Disjoint S U ∧ ChosenColumn (column t L δ a) w S L J Δ T η A ε σ ∧
        RatioAt t L δ a p ρ S) :
    ∃ S, SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ ∧
      FlatOn F a p S 10 e α ∧ FlatOn F a p S M e β ∧
      ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
        move F a u z ∈ Icc 0 L := by
  obtain ⟨U, m, size, ok⟩ := common_rows budget hp hs cv sub ha cost pk out grid nz ny bad pp room
  obtain ⟨S, free, line, ratio⟩ := choose U m size
  have valid (y) (hy : y ∈ S) := ok y (line.inside hy) (disjoint_left.mp free hy)
  have clean (y) (hy : y ∈ S) (z) (step : |z - y| = p ∨ z = y) :=
    good z (valid y hy z step).inside (valid y hy z step).clean
  have nj : p ≤ J := by linarith [(integral_nonneg budget.nonneg).trans cost]
  refine ⟨S, ⟨hp, hs, cv, sub, ha, out, budget, nh, sh, sk, pp, nj, ph, small, line, ratio,
    ?_, fun y hy => (clean y hy y (.inr rfl)).2.2.2⟩,
    fun y hy z step => (clean y hy z step).2.1,
    fun y hy z step => (clean y hy z step).2.2.1, ?_⟩
  · intro y hy z step
    have h := valid y hy z step
    exact ⟨(clean y hy z step).1, h.peak, h.grid, h.terminal⟩
  intro y hy z step u hu
  have ar := sub ((out true).sub ha left_mem_uIcc)
  have lo := abs_le.mp ((budget.shift hp hs cv ar (F.label (z, a))).trans cost)
  rw [F.position_label (z, a)] at lo
  have hi := abs_le.mp ((budget.shift hp hs cv (sub hu) (F.label (z, a))).trans cost)
  have near := abs_le.mp (show |z - y| ≤ p from
    step.elim (fun h => h.le) (fun h => by simp [h, pp.le]))
  have m := line.inside hy
  unfold move
  constructor <;> linarith [lo.1, lo.2, hi.1, hi.2, near.1, near.2, m.1, m.2]

end SquarePacking.SquareCovering.Sharp
