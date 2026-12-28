module

public import SquarePacking.WastedSpace.Transition.TrimReturn
public import SquarePacking.WastedSpace.SharpWaste.Spans.ShiftChoice
import Mathlib.Tactic.Linarith

/-! # Recovering the two span tests after the restart cutoff -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging Joint Filter

theorem trimmed_span
    {x B C F t U V V' M₀ m : ℝ}
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {j : Bool} {y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε σ (t * x ^ 12) (B / x ^ 6))
    (acc : Accuracy x ε t B T η σ Z k C U V M₀)
    (slab : JointSlab B m t (t ^ 2) x)
    (angles : FlatPaths (f j) G y (t * x ^ 12) m (t / 3))
    (flat : FlatPaths (f j) G y (t * x ^ 12) M α)
    (lower : 1 / x ^ 2 ≤ δ) (upper : δ ≤ 1 / x) (nf : 0 ≤ ξ) (fee : ξ ≤ t)
    (waste : P.waste ≤ M₀ * x ^ 18) (base : b ∈ Icc 0 (2 * M₀ + ε))
    (cap : B ≤ k) (cut : 3 * α ≤ 2 * t)
    (price : max (comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6)) 0 + 1 / x ^ 7 ≤
      t * (t * (1 / x ^ 6)))
    (pg : 0 < γ) (sg : γ ≤ 1 / 10)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    {R : Index f → Work} (covers : Guaranteed f U)
    (adj : ∀ i, Adjusted (windows f i) (R i)) (approx : Approximations f R V F V' C)
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (fin : ∀ i, (windows f i).total (R i) ≠ ∞)
    {ν : Index f → Measure ℝ}
    (law : ∀ i, TimeMeasure
      ((trimmed (windows f) (long f) (1 / x ^ 7)) i |>.value (R i)) (R i).first (R i).last (ν i))
    (bound : SectionBound (shortSet (windows f) (long f) (across (Joint.axis j))) (windows f) R
      ((Z * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * k * (1 / x ^ 6))))
    (clip : ∀ i, ((f j).large i).clipped (R ⟨j, .inl i⟩) y ≤ 1 / x ^ 7)
    (total : six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f)
      (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
      ENNReal.ofReal (2 * M₀ + ε))
    (right : Bool) :
    SpanTest a ε (b / 2 + ε) (x ^ 18) (spanCost
      (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (x ^ 2) (1 / x ^ 7) ν
      (across (Joint.axis j))
      (min y (remote L right)) (max y (remote L right))) := by
  have px := acc.pos
  have pe := acc.eps
  have pt := acc.shift
  have range : b / 2 + ε ∈ Icc ε (2 * M₀ + 2 * ε) :=
    ⟨by linarith [base.1],by linarith [base.1,base.2]⟩
  have small := (mul_le_mul_of_nonneg_left range.2 pt.le).trans acc.small
  have step : t * x ^ 12 * ((b / 2 + ε) / x ^ 12) ≤ t * (b / 2 + ε) := by
    field_simp
    exact le_rfl
  have h := span_le_six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f)
      (x ^ 2) (1 / x ^ 7) ν
    (across (Joint.axis j)) (show min y (remote L right) ≤ max y (remote L right) from min_le_max)
  have bill := (ENNReal.div_le_div_right h _).trans total
  have valid := (finite_charge (by positivity : 0 < x ^ 18)
    (show 0 ≤ 2 * M₀ + ε by linarith [base.1,base.2]) bill).1
  have back := trimmed_return (f := f) (j := j) c right flat cap cut pt pt.le price pg sg
    acc.short start stop covers adj approx work fin law bound
  have energy := energy_budget slab (f := f) (j := j) c right angles pt.le lower sg nf
    (distance_pos (pe.trans_le range.1)) step small acc.fee start stop adj approx work clip
    (ENNReal.add_ne_top.mp valid).1
  have hl := c.inner.1.trans c.inner.2
  exact finite_energy acc range upper fee (P.waste_nonneg hl hl) waste bill energy back

theorem trim_accuracy {s t ξ : ℝ} (ps : 0 < s) (pt : 0 < t)
    (floor : 4 * ξ ≤ (s / 2) ^ 2 / 4) (F N : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ t ∧ 3 * α ≤ 2 * s ∧ ∀ᶠ x : ℝ in atTop,
      max (comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6)) 0 + 1 / x ^ 7 ≤
        s * (s * (1 / x ^ 6)) := by
  obtain ⟨α,pa,ua,small,price⟩ := shift_accuracy (by positivity : 0 < s / 2) pt floor F N
  refine ⟨α,pa,ua,by linarith,?_⟩
  filter_upwards [price,eventually_gt_atTop (0 : ℝ),eventually_ge_atTop (2 / s ^ 2)]
    with x bill px big
  have p := max_le bill (by positivity)
  have fee : 1 / x ^ 7 ≤ s * (s * (1 / x ^ 6)) / 2 := by
    have b := (div_le_iff₀ (by positivity : 0 < s ^ 2)).mp big
    field_simp
    linarith
  linarith only [p,fee,show 0 ≤ s * (s * (1 / x ^ 6)) by positivity]

end SquarePacking.WastedSpace.Transition
