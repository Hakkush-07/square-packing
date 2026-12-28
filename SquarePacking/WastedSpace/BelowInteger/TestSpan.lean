module

public import SquarePacking.WastedSpace.BelowInteger.SpanEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing either span on the selected moving line
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint

theorem test_span
    {x B C F t U V V' M₀ m q : ℝ}
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ (Z * q)}
    {j : Bool} {y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε (σ * q) (t * x ^ 12) (B / x ^ 6))
    (acc : Accuracy x ε t B T η σ (Z + 6) k C U V M₀)
    (pq : 0 < q) (hx : 1 ≤ x) (room : 1 ≤ q * x ^ 9) (eq : q = 2 * (1 - a))
    (slab : JointSlab B m t (t ^ 2) x)
    (angles : FlatPaths (f j) G y (t * x ^ 12) m (t / 3))
    (flat : FlatPaths (f j) G y (t * x ^ 12) M α)
    (lower : 1 / x ^ 2 ≤ δ) (upper : δ ≤ 1 / x) (nf : 0 ≤ ξ) (fee : ξ ≤ t)
    (waste : P.waste ≤ M₀ * q * x ^ 18) (base : b ∈ Icc 0 (2 * M₀ + ε))
    (cap : B ≤ k) (cut : 3 * α ≤ 2 * t)
    (price : comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6) ≤ t * (t * (1 / x ^ 6)))
    (pg : 0 < γ) (sg : γ ≤ 1 / 10)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    {R : Index f → Work} (covers : Guaranteed f (U * q))
    (adj : ∀ i, Adjusted (windows f i) (R i)) (approx : Approximations f R V F V' C)
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (fin : ∀ i, (windows f i).total (R i) ≠ ∞)
    {ν : Index f → Measure ℝ}
    (law : ∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν i))
    (bound : SectionBound (shortSet (windows f) (long f) (across (axis j))) (windows f) R
      ((Z * q * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * k * (1 / x ^ 6))))
    (clip : ∀ i, ((f j).large i).clipped (R ⟨j, .inl i⟩) y ≤ 1 / x ^ 7)
    (total : six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (q * x ^ 18) ≤
      ENNReal.ofReal (2 * M₀ + ε))
    (right : Bool) :
    SpanTest (1 / 2) ε (b / 2 + ε) (q * x ^ 18) (spanCost (windows f) R (long f)
      (x ^ 2) (1 / x ^ 7) ν (across (axis j))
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
  have valid := (finite_charge (by positivity : 0 < q * x ^ 18)
    (show 0 ≤ 2 * M₀ + ε by linarith [base.1,base.2]) bill).1
  have back := jump_budget (f := f) (j := j) c right flat cap cut pt pt.le price pg sg
    acc.short start stop covers adj approx work fin law bound
  have energy := energy_budget slab (f := f) (j := j) c right angles pt.le lower sg nf
    (distance_pos (pe.trans_le range.1)) step small acc.fee start stop adj approx work clip
    (ENNReal.add_ne_top.mp valid).1
  have hl := c.inner.1.trans c.inner.2
  exact relative_energy acc pq hx room eq range upper fee (P.waste_nonneg hl hl) waste bill
    energy back

end SquarePacking.WastedSpace.BelowInteger
