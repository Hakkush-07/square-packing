module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PeakSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the integrated peak to one half of the variation

The additive threshold multiplies the surviving width only.
The variation and floor terms use the second label marginal.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {R : ↥f.grid → Work} {μ : ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

theorem partner_measurable (right : Bool)
    (hc : ComparisonLine f u g w cost S G x y a b T η ε σ p H) :
    Measurable (partnerLabel f u y p right) := by
  have cl : Continuous f.flow.label := continuous_iff_continuousAt.mpr
    fun z => (f.flow.hasFDerivAt_label hc.paths.smooth z).continuousAt
  exact cl.measurable.comp ((hc.launch right).measurable.prodMk measurable_const)

theorem peak_measurable (right : Bool)
    (hc : ComparisonLine f u g w cost S G x y a b T η ε σ p H) :
    Measurable (peakAt f R μ u y p right) :=
  measurable_const.add ((cell_measurable fun _ => measurable_const).comp
    (partner_measurable right hc))

include c in
theorem peak_integral (right : Bool) (pw : 0 < W) (pm : 0 ≤ μ)
    {B : ℝ} (limit : ∑ i, W * peakBill f R μ (min y (remote L right))
      (max y (remote L right)) i ≤ B) :
    (∫⁻ z in G, ENNReal.ofReal (peakAt f R μ u y p right z)) ≤
      ENNReal.ofReal μ * ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24) +
        ENNReal.ofReal (1 + H) * ENNReal.ofReal B := by
  let q := peakBill f R μ (min y (remote L right)) (max y (remote L right))
  let v := cellValue W (fun i _ => q i)
  have mv : Measurable v := cell_measurable fun _ => measurable_const
  have nq (i) : 0 ≤ q i := peakBill_nn f R _ _ _ _
  have nv (t) : 0 ≤ v t := cell_nonneg (fun i _ => nq i) _
  have cost := c.paths.labels_integral (c.launch right) c.sample mv.ennreal_ofReal
  have price : (∫⁻ t, ENNReal.ofReal (v t)) ≤ ENNReal.ofReal B :=
    (cell_constant pw nq).trans_le (ENNReal.ofReal_le_ofReal limit)
  have split (z) : ENNReal.ofReal (peakAt f R μ u y p right z) = ENNReal.ofReal μ +
      ENNReal.ofReal (v (partnerLabel f u y p right z)) := ENNReal.ofReal_add pm (nv _)
  simp_rw [split]
  rw [lintegral_add_left measurable_const,setLIntegral_const]
  exact add_le_add (mul_le_mul_right ((measure_mono c.paths.subset).trans c.line.size) _)
    (cost.trans (mul_le_mul_right price _))

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f' : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

theorem weighted_peaks (R : Index f' → Work) (j : Bool)
    {u g w cost : ℝ → ℝ} {S G : Set ℝ} {x y a b T η ε σ p H : ℝ}
    (line : ComparisonLine (f' j) u g w cost S G x y a b T η ε σ p H)
    (right : Bool) (pw : 0 < W) (pm : 0 ≤ μ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ) :
    let l := min y (remote L right)
    let v := max y (remote L right)
    let z := peakOn (windows f') R (long f') W μ (across (axis j)) l v
    let r' := fun i => R ⟨j,.inl i⟩
    z ≠ ∞ → (∀ i, ((f' j).large i).clipped (r' i) y ≤ μ) →
      ((∫⁻ t in G, ENNReal.ofReal (peakAt (f' j) r' μ u y p right t)) ≤
        ENNReal.ofReal μ * ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24) +
          ENNReal.ofReal (1 + H) * ENNReal.ofReal
            (z.toReal / 2 + 2 * ξ * ((diskArea 200).toReal * P.waste))) ∧
      ∀ t ∈ G, ∀ s ∈ spanInterval L y right,
        profileAt (f' j) r' u y p right t s ≤ peakAt (f' j) r' μ u y p right t := by
  intro l v z r' fin cap
  have hl := line.inner.1.trans line.inner.2
  exact ⟨peak_integral line right pw pm (R := r') (peak_total f' R j μ l v hl pw sg nf fin),
    fun _ ht _ hs => line.profile_peak right pw pm cap
      (grid_finite pw (grid_peak f' R j μ l v) fin) ht hs⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
