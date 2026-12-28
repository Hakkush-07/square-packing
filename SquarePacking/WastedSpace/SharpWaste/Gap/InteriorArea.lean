module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalTurns
import Mathlib.Tactic.Ring

/-! # The interior term of the physical derivative across the entire mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

theorem physicalInner_continuous (h : TransversePair F G) (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    Continuous (physicalInner F G g a b) :=
  ((inner_continuous F h.smooth hg (h.time_continuous a) (h.time_continuous b)).comp
    (h.crossing_continuous a)).mul (h.rate_continuous a)

theorem physical_inner_cost (h : TransversePair F G) (g : Point → ℝ) (a b : ℝ)
    {X : Set ℝ} (mx : MeasurableSet X) :
    (∫⁻ x in X, ‖physicalInner F G g a b x‖ₑ) =
    ∫⁻ y in leafX F G a ⁻¹' X,
      ENNReal.ofReal |innerTurns F g y (leafTime F G a y) (leafTime F G b y)| := by
  have eq : leafX F G a ⁻¹' X = crossingLabel G F a '' X := by
    ext y
    constructor
    · intro hy
      exact ⟨_,hy,h.leaf_label a y⟩
    rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,h.leaf_inverse]
  rw [eq,lintegral_image_eq_lintegral_abs_deriv_mul (f' := crossingRate G F a) mx
    (fun x _ => (crossing_derivative G F h.smooth h.normal a x).hasDerivWithinAt)
    (h.labels a).1.injOn]
  apply lintegral_congr
  intro x
  dsimp only [physicalInner]
  rw [← ofReal_norm,Real.norm_eq_abs,abs_mul,mul_comm,ENNReal.ofReal_mul (abs_nonneg _)]

/-- Time order may be reversed. Membership in the band or thin union
is only used on actual flights from the sets X. -/
theorem physical_inner_area (h : TransversePair F G) (hg : ContDiff ℝ 1 g)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {X : ℕ → Set ℝ} (mx : ∀ i ∈ I, MeasurableSet (X i)) {Y : Set Point} (my : MeasurableSet Y)
    (cover : ∀ i ∈ I, ∀ y, leafX F G (a i) y ∈ X i →
      ∀ t ∈ uIoc (leafTime F G (a i) y) (leafTime F G (b i) y), (F.sectionPath y t).swap ∈ Y) :
    (∑ i ∈ I, ∫⁻ x in X i, ‖physicalInner F G g (a i) (b i) x‖ₑ) ≤ phaseVariation g Y := by
  apply le_trans _ (inner_area F h.smooth hg
    (fun i => h.time_continuous (a i)) (fun i => h.time_continuous (b i)) (h.separated ord)
    (fun i hi => (h.x_continuous (a i)).measurable (mx i hi)) my cover)
  exact (Finset.sum_congr rfl fun i hi => physical_inner_cost h g (a i) (b i) (mx i hi)).le

end SquarePacking.WastedSpace.SharpWaste.Gap
