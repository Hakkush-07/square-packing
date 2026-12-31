module

public import SquarePacking.SquareCovering.Sharp.VariationMeasure
public import SquarePacking.SquareCovering.Sharp.SpanMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flux, mask costs and the signed return charged to one physical measure -/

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

theorem cover_flux :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
    (∫⁻ u, lineFlux (d.sectionVelocity (speed t L δ)) u) ≤
      ENNReal.ofReal (C * (n - L ^ 2 : ℝ)) := by
  obtain ⟨M, pm, ctrl⟩ := mass_control
  have nn := variation_nonneg
  let b := kernelVariation * (40 * M)
  have nb : 0 ≤ b := by unfold b; positivity
  refine ⟨b * (diskArea 12).toReal + 1, by positivity, ?_⟩
  intro n t L δ c hl hp hs d
  let v := d.sectionVelocity (speed t L δ)
  obtain ⟨cv, lim, _⟩ := flow c hl (ctrl hl c) hp hs d
  have eq : (∫⁻ u, lineFlux v u) = ∫⁻ p, ENNReal.ofReal |transverseDerivative v p| := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _
      (continuous_transverseDerivative cv).abs.measurable.ennreal_ofReal.aemeasurable]
    rfl
  rw [eq]
  have le (p) : |transverseDerivative v p| ≤ b * density t L 12 (d.physical p) := by
    apply (lim p).trans_eq
    simp only [b, density, mul_assoc]
  apply le_trans (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (le p)))
  obtain ⟨ii, cost⟩ := density_integral c hl 12
  have m : Integrable (fun p => b * density t L 12 (d.physical p)) :=
    ((physical_volume d).integrable_comp_of_integrable ii).const_mul b
  rw [← ofReal_integral_eq_lintegral_ofReal m (ae_of_all _ fun _ =>
    mul_nonneg nb ENNReal.toReal_nonneg), integral_const_mul, integral_physical, cost, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)))

def maskCost (Z K δ T η σ : ℝ) (flux : ℝ≥0∞) :=
  ENNReal.ofReal Z * ENNReal.ofReal (4 * T / η) + ENNReal.ofReal K * flux +
    ENNReal.ofReal K * ENNReal.ofReal (2 * δ * 2) * ENNReal.ofReal (4 * σ / η ^ 2)

def returnPrice (Z K δ T η σ B p : ℝ) (charge area lines flux : ℝ≥0∞) :=
  ENNReal.ofReal p * (charge + 4 * maskCost Z K δ T η σ flux) +
    4 * endpointPrice area lines flux K (2 * δ) B p

variable {Z B a η τ J Δ A ε β κ : ℝ} {R : Set ℝ} {w χ : ℝ → ℝ}
    {ν : ↥I → Measure ℝ} {G : Set ℝ} {ξ g : Point → ℝ≥0∞} {area lines flux : ℝ≥0∞}

theorem return_price (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nk : 0 ≤ K) (nb : 0 ≤ B)
    (cv : ContDiff ℝ 1 (TransportDirection.vertical.sectionVelocity (speed t L δ)))
    (pieces : Pieces Finset.univ (ribbons F σ P K) (tasks P) .vertical K)
    (bound : Spans.SectionBound Finset.univ (ribbons F σ P K) (tasks P) Z)
    (law : VariationLaw F σ P K ν)
    (field : FieldEstimate t L δ α e κ τ (shortField F σ P K) ξ area)
    (line : ChosenColumn (column t L δ a) w G L J Δ T η A ε β)
    (gate : Gate χ) (mr : MeasurableSet R) (supp : ∀ x ∉ R, χ x = 0)
    (mg : Measurable g) (ig : (∫⁻ z, g z) ≤ lines)
    (cf : (∫⁻ u, lineFlux (TransportDirection.vertical.sectionVelocity (speed t L δ)) u) ≤ flux)
    (hor : Controlled (fun z => ‖vector t L δ z‖) g)
    (vert : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap)) (h : ℝ) :
    ∃ f : Point → ℝ≥0∞, Measurable f ∧
      (∫⁻ z, f z) ≤ returnPrice Z K δ T η β B |h|
        (shortVariation F σ P K ν (zone .vertical R)) area lines flux ∧
      Pays (fun z => ‖vector t L δ z‖) (shortField F σ P K) χ
        (mask η (column t L δ a)) (mask η (-column t L δ a)) B h ξ f := by
  let v := TransportDirection.vertical.sectionVelocity (speed t L δ)
  let f := column t L δ a
  have m : SignMasks f w η (4 * β / η ^ 2) (4 * T / η) := by
    simpa only [one_pow, div_one, mul_one] using line.masks
  have mw : Measurable (maskRate η w) := measurable_const.mul line.rate.rate.measurable
  have pay := physical_return pieces bound law hp nk cv gate mr supp
    m.pos m.neg m.disjoint mw h
  have vel (p) : |v p| ≤ 2 * δ := by
    simpa only [Real.norm_eq_abs] using velocity_norm t L hp .vertical p
  obtain ⟨q, mq, cost, ok⟩ := paid_drops hor vert (by positivity) vel cv pieces.measurable
    (vector_continuous t L hp hs).norm.measurable field.measurable mg gate.toCut m.pos.toCut
    m.neg.toCut (fun t x => (pieces.field_cap nk t x).2) (fun _ => norm_nonneg _) nb
    field.total field.upper ig cf pay
  refine ⟨q, mq, cost.trans (add_le_add (mul_le_mul_right (add_le_add le_rfl ?_) _) le_rfl), ok⟩
  have aux (ψ) (size : Spans.mass ψ ≤ ENNReal.ofReal (4 * β / η ^ 2)) :
      Spans.tail Z K (2 * δ) v ψ (maskRate η w) ≤ maskCost Z K δ T η β flux := by
    unfold Spans.tail maskCost
    exact add_le_add (add_le_add (mul_le_mul_right m.variation _) (mul_le_mul_right cf _))
      (mul_le_mul_right size _)
  have l := aux _ m.positive
  have r := aux _ m.negative
  exact (add_le_add (add_le_add l l) (add_le_add r r)).trans_eq (by ring)

end SquarePacking.SquareCovering.Sharp
