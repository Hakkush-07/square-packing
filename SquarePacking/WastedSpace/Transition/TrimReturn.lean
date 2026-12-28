module

public import SquarePacking.WastedSpace.Transition.TrimDensity
import Mathlib.Tactic.Linarith

/-! # The return estimate with the actual variation of the cut profile -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging Joint

theorem trimmed_return {x B C F t rate U : ℝ}
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {j : Bool} {p y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε σ p (B / x ^ 6))
    (right : Bool) (flat : FlatPaths (f j) G y p M α)
    (cap : B ≤ k) (cut : 3 * α ≤ 2 * t) (pt : 0 < t)
    (nr : 0 ≤ rate) (price : max (comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6)) 0 + 1 / x ^ 7 ≤
      rate * (t * (1 / x ^ 6)))
    (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nc : 0 ≤ C)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    {R : Index f → Work} {V V' : ℝ} (covers : Guaranteed f U)
    (adj : ∀ i, Adjusted (windows f i) (R i)) (approx : Approximations f R V F V' C)
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (fin : ∀ i, (windows f i).total (R i) ≠ ∞)
    {ν : Index f → Measure ℝ}
    (law : ∀ i, TimeMeasure
      ((trimmed (windows f) (long f) (1 / x ^ 7)) i |>.value (R i)) (R i).first (R i).last (ν i))
    (bound : SectionBound (shortSet (windows f) (long f) (across (Joint.axis j))) (windows f) R
      ((Z * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * k * (1 / x ^ 6)))) :
    let mass := returnOn (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) ν
      (across (Joint.axis j)) (min y (remote L right)) (max y (remote L right))
    2 * pathMass (f j) G u y p right (jumpPart (t * (1 / x ^ 6))) ≤
      jumpBudget x p B T η σ Z k δ C U rate P.waste mass := by
  intro mass
  have hl := c.inner.1.trans c.inner.2
  have hs : δ ≤ Real.pi / 8 := by
    have h := c.small
    unfold slopeCutoffAngle at h
    linarith [Real.pi_pos]
  have px : 0 < x := by linarith [c.large]
  have pe : 0 < 1 / x ^ 6 := by positivity
  have nB := c.peak
  rw [le_div_iff₀ (by positivity),zero_mul] at nB
  have nk := nB.trans cap
  have sel := selection f (sq_nonneg _) pg sg (by linarith) (by linarith) adj
  obtain ⟨η',κ,ready⟩ := work
  have pieces : RowPieces f R (!j) :=
    short_pieces (parallel f) ready (P.pinwheelCompletion_disjoint hl hl) c.pos hs nk pe sel _
  obtain ⟨E,me,ce,le,high⟩ := row_transfer pieces hl c.pos nc adj ⟨η',κ,ready⟩ covers
    (approx (!j)).2.2
  have eq : Joint.axis (!j) = across (Joint.axis j) := by cases j <;> rfl
  have nm : 0 ≤ 1 / x ^ 7 := by positivity
  have orig : Pieces (shortSet (windows f) (long f) (Joint.axis (!j))) (windows f) R
      (Joint.axis (!j)) (2 * k * (1 / x ^ 6)) := pieces
  obtain ⟨top,bottom⟩ := transfer_trim (P := P) nm orig (by positivity) le high
  have tr := trimmed_pieces nm orig
  rw [eq] at top bottom tr
  rw [eq] at orig
  obtain ⟨χ,gate⟩ := choose_gate c.inner right
  obtain ⟨A',ma,area,paid⟩ := density_of_pieces (P := P)
    (h := -stepSize (across (Joint.axis j)) right p) (D := 2 * (p / x))
    hl c.pos hs _ (fun i => by
      obtain ⟨b,l,r⟩ := ready i
      exact ⟨b,l,trim_ready r (long f i) _⟩)
    (trim_finite (long f) fin _) nk pe tr law (trimmed_sections nm orig bound)
    gate.toGate gate.outside c.line.masks c.line.rate.rate.measurable
    (mul_nonneg (by norm_num) (div_nonneg c.step.le px.le)) me ce top
  rw [abs_neg,step_abs _ _ c.step] at area
  have cut' := mul_le_mul_of_nonneg_right cut pe.le
  rw [mul_assoc 2] at cut'
  have cap' : B / x ^ 6 ≤ k * (1 / x ^ 6) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right cap pe.le
  exact c.jump_integral right gate paid bottom flat cut' cap' (by positivity) nr price ma area

end SquarePacking.WastedSpace.Transition
