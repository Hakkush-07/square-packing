module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.TileCap
public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tighten the cap on both spans using actual tiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans

/-- The integral of the hole density on the chosen line is at most one.
Discard a set of length at most x^13 before recovering individual tiles. -/
theorem remove_holes {ι : Type} (tile : ι → UnitSquare)
    (d : TransportDirection) {x y q : ℝ} (px : 0 < x) (pq : 0 < q)
    (large : rawFactor / q ≤ x)
    (holes : (∫⁻ t, ENNReal.ofReal (windowDensity tile (d.physical (y, t)))) ≤ 1) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (x ^ 13) ∧
      ∀ t ∉ V, rawFactor * wasteAt tile (d.physical (y, t)) ≤ q / x ^ 12 := by
  have pr := rawFactor_pos
  have threshold : 0 < (q / x ^ 12) / rawFactor := by positivity
  have bound : 1 ≤ x ^ 13 * (q / x ^ 12 / rawFactor) := by
    field_simp
    linarith only [(div_le_iff₀ pq).mp large]
  have cont : Continuous (fun t => windowDensity tile (d.physical (y, t))) :=
    (continuous_hole_charge _ 200).comp
      (d.physical.continuous.comp ((continuous_const (y := y)).prodMk continuous_id'))
  obtain ⟨V,mv,vol,good⟩ := width_markov cont.measurable.ennreal_ofReal threshold
    (holes.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal bound))
  refine ⟨V,mv,vol,fun t ht => ?_⟩
  rw [mul_comm,← le_div_iff₀ pr]
  exact (wasteAt_le_windowDensity ..).trans ((ENNReal.ofReal_le_ofReal_iff threshold.le).mp
    (good t ht))

theorem sample_cap {n : ℕ} {x s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) (x ^ 30) (x ^ 30)} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {p y a b T η ε σ H : ℝ} {u w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine f u (fun t => magnitude P.pinwheelCompletion δ (across d) (y, t))
      w cost S G x y a b T η ε σ p H)
    (holes : (∫⁻ t, ENNReal.ofReal
      (windowDensity P.pinwheelCompletion ((across d).physical (y, t)))) ≤ 1)
    (pe : 0 < ε) (ps : 0 < σ) (nb : 0 ≤ b) (sa : 6 * σ < 2 * (1 - a))
    (large : rawFactor / min ε (η / 2) ≤ x) (room : T ^ 2 / σ ≤ x ^ 11)
    {t P₀ : ℝ} (nt : 0 ≤ t) (single : SingleHigh P.pinwheelCompletion δ t P₀) :
    ∃ b' ∈ Icc 0 b, TileCap P b' ε ∧ ∃ G' ⊆ G,
      ComparisonLine f u (fun z => magnitude P.pinwheelCompletion δ (across d) (y, z))
        w cost G' G' x y a b' T η ε (2 * σ) p H := by
  have px : 0 < x := by linarith [c.large]
  have sd : δ ≤ Real.pi / 8 := c.small.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  obtain ⟨V,mv,vol,good⟩ := remove_holes P.pinwheelCompletion (across d) px
    (lt_min pe (half_pos c.angle)) large holes
  have loss : (T / x ^ 12) ^ 2 * x ^ 13 ≤ σ := by
    field_simp
    linarith only [(div_le_iff₀ ps).mp room]
  have energy := thin_energy c.paths.measurable mv vol (fun z _ => c.line.rate.max_bound z)
    loss ps.le c.paths.energy
  have ne : (G \ V).Nonempty := by
    by_contra! he
    rw [he,setLIntegral_empty] at energy
    exact (not_lt_of_ge energy) (ENNReal.ofReal_pos.mpr (by linarith only [sa]))
  have sub : G \ V ⊆ S := sdiff_subset.trans c.paths.subset
  obtain ⟨b',hb,tile,cap⟩ := tile_cap (P := P) px nb pe ne
      (fun z hz => (c.line.angles z (sub hz)).2.2) (by
    intro z hz
    have l := c.line.angles z (sub hz)
    have gap := div_lt_div_of_pos_right
      ((min_le_right ε (η / 2)).trans_lt (half_lt_self c.angle)) (pow_pos px 12)
    obtain ⟨i,hi⟩ := raw_tile (P := P) (by positivity) c.pos sd nt single rfl
      (gap.trans_le (l.1.trans l.2.1)) (good z hz.2)
    exact ⟨i,hi.trans (div_le_div_of_nonneg_right (min_le_left ..) (by positivity))⟩)
  have le : ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24) ≤
      ENNReal.ofReal (4 * (2 * σ) / η ^ 2 * x ^ 24) := by
    gcongr
    linarith
  have m := c.line.masks
  have ms := c.paths.measurable.diff mv
  refine ⟨b',hb,tile,G \ V,sdiff_subset,c.buffer,c.large,c.pos,c.small,c.first,c.last,c.inner,
    c.step,c.upper,c.peak,c.angle,?_,c.trace,fun z hz => c.inc z (sub hz),?_,c.source⟩
  · refine ⟨c.line.rate,⟨m.pos,m.neg,m.disjoint,m.size.trans le,m.positive.trans le,
      m.negative.trans le,m.variation⟩,ms,(measure_mono sub).trans (c.line.size.trans le),
      sub.trans c.line.inside,?_,fun z hz => c.line.stable z (sub hz),
      (ENNReal.ofReal_le_ofReal (by linarith only [ps])).trans energy⟩
    intro z hz
    have l := c.line.angles z (sub hz)
    exact ⟨l.1,l.2.1,cap z hz⟩
  exact ⟨⟨ms,Subset.rfl,(ENNReal.ofReal_le_ofReal (by linarith only [ps])).trans energy,
    fun z hz => c.paths.safe z hz.1⟩,c.paths.budget,c.paths.smooth,c.paths.low,
    c.paths.small,c.paths.travel⟩

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
