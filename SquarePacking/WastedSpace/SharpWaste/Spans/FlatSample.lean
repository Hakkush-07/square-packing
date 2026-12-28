module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two flatness tests on all four comparisons

The flatness scales used for the restarted profiles and the
joint-angle estimate need not agree. Remove the exceptional
heights for both tests and both shifts in a single step.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

def FlatPaths (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (G : Set ℝ) (y p m a : ℝ) :=
  ∀ z ∈ G, ∀ v, |v - z| = p ∨ v = z → ∀ t ∈ Icc (-5) (L + 5),
    transverseFlat P (across d) m e a (t,move f.flow y t v)

include c in
theorem ComparisonLine.thin (ps : 0 < σ) {V : Set ℝ} {B : ℝ} (mv : MeasurableSet V)
    (size : volume V ≤ ENNReal.ofReal B) (loss : (T / x ^ 12) ^ 2 * B ≤ σ) :
    ComparisonLine f u g w cost S (G \ V) x y a b T η ε (2 * σ) p H := by
  have le : ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24) ≤
      ENNReal.ofReal (4 * (2 * σ) / η ^ 2 * x ^ 24) := by
    gcongr
    linarith
  have m := c.line.masks
  have line : SampleLine u g w S x a b T η ε (2 * σ) L (L / x ^ 9) :=
    ⟨c.line.rate,⟨m.pos,m.neg,m.disjoint,m.size.trans le,m.positive.trans le,
      m.negative.trans le,m.variation⟩,c.line.measurable,c.line.size.trans le,c.line.inside,
      c.line.angles,c.line.stable,(ENNReal.ofReal_le_ofReal (by linarith)).trans c.line.energy⟩
  have cut := thin_energy c.paths.measurable mv size (fun t _ => c.line.rate.max_bound t)
    loss ps.le c.paths.energy
  have paths : PathData f u cost S (G \ V) x y a p (2 * σ) H :=
    ⟨⟨c.paths.measurable.diff mv,sdiff_subset.trans c.paths.subset,
      (ENNReal.ofReal_le_ofReal (by linarith)).trans cut,fun z hz => c.paths.safe z hz.1⟩,
      c.paths.budget,c.paths.smooth,c.paths.low,c.paths.small,c.paths.travel⟩
  exact ⟨c.buffer,c.large,c.pos,c.small,c.first,c.last,c.inner,c.step,c.upper,c.peak,c.angle,
    line,c.trace,c.inc,paths,c.source⟩

include c in
theorem ComparisonLine.shifted_inside {z v : ℝ} (hz : z ∈ G) (hv : |v - z| = p ∨ v = z) :
    v ∈ Icc 0 L := by
  have small : p ≤ L / x ^ 9 := by linarith [c.step,c.upper,c.buffer]
  have step : |v - z| ≤ p := by
    rcases hv with e|e
    · exact e.le
    rw [e,sub_self,abs_zero]
    exact c.step.le
  obtain ⟨a,b⟩ := abs_le.mp step
  have h := c.line.inside (c.paths.subset hz)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem remove_shifts {X : Set ℝ} {B : ℝ} (nb : 0 ≤ B) (size : volume X ≤ ENNReal.ofReal B)
    (p : ℝ) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (3 * B) ∧
      ∀ z ∉ V, ∀ v, |v - z| = p ∨ v = z → v ∉ X := by
  obtain ⟨V,mv,cv,ok⟩ := triple_loss (measurableSet_toMeasurable volume X) nb
    (by rw [measure_toMeasurable]; exact size) p
  refine ⟨V,mv,cv,?_⟩
  intro z hz v hv x
  have h := subset_toMeasurable volume X x
  obtain ⟨a,b,c⟩ := ok z hz
  rcases hv with m|rfl
  · rcases le_total 0 (v - z) with pos|neg
    · rw [abs_of_nonneg pos] at m
      exact b (by rwa [show z + p = v by linarith])
    rw [abs_of_nonpos neg] at m
    exact c (by rwa [show z + -p = v by linarith])
  exact a h

end SquarePacking.WastedSpace.SharpWaste.Spans
