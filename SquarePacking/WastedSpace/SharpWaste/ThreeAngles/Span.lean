module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Uniform
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Budget
public import SquarePacking.WastedSpace.SharpWaste.Spans.TestSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two finite tests use one span and one return measure
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Charging Spans.Joint

def OneSpan (r ε d A E : ℝ) (P N : ℝ≥0∞) :=
  ∀ first, 2 * (1 - r) ≤
    leading first d A (normalized E P) (normalized E N) + tolerance ε / 2

theorem separate_span
    {x B C F t U V V' M₀ m lo hi d : ℝ}
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {j : Bool} {y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε σ (t * x ^ 12) (B / x ^ 6))
    (acc : Parameters x ε t B T η σ Z k C U (V + 2 * rawFactor) M₀)
    (fits : Fits lo hi ε M₀
      (finiteCost t B T η (4 * σ / η ^ 2) Z k C U (V + 2 * rawFactor) M₀ (1 / x)))
    (pv : 0 ≤ V) (pd : 0 < d) (hd : d ∈ Icc lo hi)
    (single : SingleHigh P.pinwheelCompletion δ (t * (1 / x ^ 6)) (d * (1 / x ^ 6)))
    (slab : JointSlab B m t (t ^ 2) x)
    (angles : FlatPaths (f j) G y (t * x ^ 12) m (t / 3))
    (flat : FlatPaths (f j) G y (t * x ^ 12) M α)
    (lower : 1 / x ^ 2 ≤ δ) (upper : δ ≤ 1 / x) (nf : 0 ≤ ξ) (fee : ξ ≤ t)
    (waste : P.waste ≤ M₀ * x ^ 18) (base : b ∈ Icc 0 (2 * M₀ + ε))
    (cap : B ≤ k) (cut : 3 * α ≤ 2 * t)
    (price : comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6) ≤ t * (t * (1 / x ^ 6)))
    (pg : 0 < γ) (sg : γ ≤ 1 / 10)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    {R : Index f → Work} (covers : Guaranteed f U)
    (adj : ∀ i, Adjusted (windows f i) (R i)) (approx : Approximations f R V F V' C)
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (fin : ∀ i, (windows f i).total (R i) ≠ ∞)
    {ν : Index f → Measure ℝ}
    (law : ∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν i))
    (bound : SectionBound (shortSet (windows f) (long f) (across (axis j))) (windows f) R
      ((Z * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * k * (1 / x ^ 6))))
    (clip : ∀ i, ((f j).large i).clipped (R ⟨j, .inl i⟩) y ≤ 1 / x ^ 7)
    (total : six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
      ENNReal.ofReal (2 * M₀ + ε))
    (right : Bool) :
    OneSpan a ε d (b / 2 + ε) (x ^ 18)
      (peakOn (windows f) R (long f) (x ^ 2) (1 / x ^ 7) (across (axis j))
        (min y (remote L right)) (max y (remote L right)))
      (returnOn (windows f) R (long f) ν (across (axis j))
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
  have h := span_le_six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν
    (across (axis j)) (show min y (remote L right) ≤ max y (remote L right) from min_le_max)
  have bill := (ENNReal.div_le_div_right h _).trans total
  let z := peakOn (windows f) R (long f) (x ^ 2) (1 / x ^ 7) (across (axis j))
    (min y (remote L right)) (max y (remote L right))
  let n' := returnOn (windows f) R (long f) ν (across (axis j))
    (min y (remote L right)) (max y (remote L right))
  have limit : 0 ≤ 2 * M₀ + ε := by linarith [base.1,base.2]
  have u₀ := finite_charge (by positivity : 0 < x ^ 18) limit ((ENNReal.div_le_div_right
    (show z ≤ z + n' from le_add_right le_rfl) _).trans bill)
  have v₀ := finite_charge (by positivity : 0 < x ^ 18) limit ((ENNReal.div_le_div_right
    (show n' ≤ z + n' from le_add_left le_rfl) _).trans bill)
  have back := jump_budget (f := f) (j := j) c right flat cap cut pt pt.le price pg sg
    acc.short start stop covers adj approx work fin law bound
  intro first
  have energy := separate_budget slab (f := f) (j := j) c right first angles pt.le lower
    sg nf pd pv single step small acc.fee start stop adj approx work clip u₀.1
  have hl := c.inner.1.trans c.inner.2
  have reduce : keep first z ≤ z := by cases first <;> simp [keep]
  have smallBill := (ENNReal.div_le_div_right (add_le_add_left reduce n') _).trans bill
  have pay := normalized_energy acc pd (jumpRate_nn first pd) range upper fee
    (P.waste_nonneg hl hl) waste smallBill energy back
  have eq : normalized (x ^ 18) (keep first z) = keep first (normalized (x ^ 18) z) := by
    cases first <;> simp [keep,normalized]
  rw [eq] at pay
  have bound' := pay.trans (fits first d hd _ range (normalized (x ^ 18) z)
    ⟨ENNReal.toReal_nonneg,by rw [u₀.2.2]; exact u₀.2.1⟩ (normalized (x ^ 18) n')
    ⟨ENNReal.toReal_nonneg,by rw [v₀.2.2]; exact v₀.2.1⟩).le
  change 2 * (1 - a) ≤ leading first d _ (normalized (x ^ 18) z)
    (normalized (x ^ 18) n') + tolerance ε / 2
  linarith only [bound',acc.loss]

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
