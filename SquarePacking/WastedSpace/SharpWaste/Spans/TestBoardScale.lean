module

public import SquarePacking.WastedSpace.SharpWaste.Spans.MatchedTests
public import SquarePacking.WastedSpace.SharpWaste.Spans.TestSpan
public import SquarePacking.WastedSpace.SharpWaste.Spans.ShiftChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pass from rescaled boards to the two original span tests
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint FourAngles

theorem axis_exists (d : TransportDirection) : ∃ j, across (axis j) = d := by
  cases d
  · exact ⟨false,rfl⟩
  exact ⟨true,rfl⟩

theorem both_of_tests {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {α : Type} [Fintype α] {Q : α → Tube tile δ} {R : α → Work} {long : α → Bool}
    {W μ : ℝ} {ν : α → Measure ℝ} {d : TransportDirection} {y L a ε E : ℝ}
    (hy : y ∈ Icc 0 L)
    (h : ∀ right, SpanTest a ε (normalized E (baseCost Q R long W μ d) / 2 + ε) E
      (spanCost Q R long W μ ν d (min y (remote L right)) (max y (remote L right)))) :
    BothSpans Q R long W μ ν d a ε E := by
  obtain ⟨u,v⟩ := remote_order hy
  refine ⟨_,_,_,u,v,?_,?_⟩
  · simpa only [min_eq_right u,max_eq_left u] using h false
  simpa only [min_eq_left v,max_eq_right v] using h true

theorem test_board_on {spec : Specification} {a ε b K J A ρ D h M α B Z : ℝ}
    {boards : ℕ → ℝ} (side : Tendsto boards atTop atTop) {valid : ℕ → ℝ → Prop}
    (admissible : ∀ᶠ k in atTop, ∃ l, valid l (boards k))
    (good : ∀ᶠ x : ℝ in atTop, ∀ {l : ℕ} {δ : ℝ}, valid l (x ^ 30) →
      1 / x ^ 2 ≤ δ → δ ≤ 1 / x → δ ≤ slopeCutoffAngle →
        TestBoard spec a ε b K J A ρ D h M α B Z x (x ^ 30) δ) :
    ∀ᶠ k : ℕ in atTop,
      let L := boards k
      TestBoard spec a ε b K J A ρ D h M α B Z (rootScale L) L (L ^ (-(1 / 20) : ℝ)) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp side
  have lim : Tendsto (fun x : ℝ => 1 / x) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero
  have pos : 0 < slopeCutoffAngle := by unfold slopeCutoffAngle; positivity
  filter_upwards [admissible,grow.eventually good,side.eventually (eventually_ge_atTop 1),
    grow.eventually (lim.eventually (ge_mem_nhds pos))]
    with k live chk large cut
  obtain ⟨l,hl⟩ := live
  obtain ⟨eq,_,lo,hi⟩ := root_laws large
  have test : TestBoard spec a ε b K J A ρ D h M α B Z (rootScale (boards k))
      (rootScale (boards k) ^ 30) ((boards k) ^ (-(1 / 20) : ℝ)) :=
    chk (l := l) (eq ▸ hl : valid l (rootScale (boards k) ^ 30)) lo hi (hi.trans cut)
  rw [← eq] at test
  intro L n
  exact test (n := n)

theorem test_board_scale {spec : Specification} {a ε b K J A ρ D h M α B Z : ℝ} (ha : 0 < a)
    (good : ∀ᶠ x : ℝ in atTop, ∀ {l : ℕ} {δ : ℝ}, x ^ 30 = (l : ℝ) + a →
      1 / x ^ 2 ≤ δ → δ ≤ 1 / x → δ ≤ slopeCutoffAngle →
        TestBoard spec a ε b K J A ρ D h M α B Z x (x ^ 30) δ) :
    ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + a
      TestBoard spec a ε b K J A ρ D h M α B Z (rootScale L) L (L ^ (-(1 / 20) : ℝ)) :=
  test_board_on (valid := fun l L => L = (l : ℝ) + a)
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right ha.le) tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun k => ⟨k,rfl⟩) good

end SquarePacking.WastedSpace.SharpWaste.Spans
