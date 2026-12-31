module

public import SquarePacking.SquareCovering.Sharp.SlabFit
public import SquarePacking.WastedSpace.SharpWaste.SlabData
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated slab charge independent of the choice of the second height -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K T δ e B N M : ℝ}

def startFactor (K : ℝ) := (112 * K + 160 * kernelVariation * K) * (diskArea 12).toReal

/-- Only the large slab costs use the inverse cube of the scale. Its
coefficient is independent of the tilt band and the trace radius. -/
theorem covering_slabs (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p)) (nt : 0 ≤ T)
    (pn : 0 < N) (hp : 0 < δ) (small : δ ≤ 1 / 4) (pe : 0 < e) (se : e ≤ 1 / 4)
    (room : slabCap K T N * e ≤ δ / 4) (fit : 1 + B * slabCap K T N ≤ M) (big : 1 ≤ B) :
    let E := (n : ℝ) - L ^ 2
    ∃ (S : Set Point) (D : Point → ℝ), MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (startFactor K * E / e ^ 2 + slabFactor B * E / e ^ 3 / N) ∧
      Integrable D ∧ (∀ p, 0 ≤ D p) ∧ (∫ p, D p) ≤ slabConstant K T N * slabFactor B * E / e ∧
      ∀ p ∉ S, ‖vector t L δ p‖ ≤ T * e → ∀ z : Point, z.1 = p.1 → |z.2 - p.2| ≤ B / e ^ 2 →
        ∀ {g j D₁ D₂ : ℝ}, RowFit t L p M e T g D₁ → RowFit t L z M e T j D₂ →
          |g - j| ≤ D₁ + D₂ + 6 * (4 + 32 * T) * (D₁ + 2 * D₂ + D p) := by
  intro E
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have pb : 0 < B := by linarith
  have ne : 0 ≤ E := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have sf : 0 ≤ startFactor K := by have := variation_nonneg; unfold startFactor; positivity
  have bf : 0 ≤ slabFactor B := by unfold slabFactor; positivity
  obtain ⟨cv, _, flows⟩ := flow c hl h hp hs .vertical
  obtain ⟨F⟩ := flows 0
  let w := density t L 200
  have cw : Continuous w := continuous_density ..
  have nw (z) : 0 ≤ w z := ENNReal.toReal_nonneg
  obtain ⟨iw, mass⟩ := density_integral c hl 200
  let m := slabMass F w (1 / e) (B / e ^ 2)
  have cm : Continuous m := continuous_slabMass F cv cw (by positivity) _
  have nm (p) : 0 ≤ m p := slab_nonneg F nw _ (by positivity) p
  obtain ⟨ii, eq⟩ := slab_average F cv cw nw iw (one_div_pos.mpr pe)
    (by positivity : 0 < B / e ^ 2)
  have total : (∫ p, m p) = slabFactor B * E / e ^ 3 := by
    change (∫ p, w p) = _ at mass
    rw [eq, mass]
    unfold slabFactor E
    field_simp
    ring
  obtain ⟨f, fi, nf, cost, start⟩ := slab_start c hl hk h hp hs pe (by linarith)
  let U := {p | e ≤ f p}
  let V := {p | N ≤ m p}
  have mv : MeasurableSet V := (isClosed_le continuous_const cm).measurableSet
  let D := fun p => e ^ 2 * (slabConstant K T N * m p)
  refine ⟨toMeasurable volume U ∪ V, D, (measurableSet_toMeasurable ..).union mv, ?_,
    (ii.const_mul _).const_mul _, fun p => mul_nonneg (sq_nonneg _)
      (mul_nonneg (slabConstant_nonneg hk nt pn) (nm p)), ?_, ?_⟩
  · have area : volume U ≤ ENNReal.ofReal (startFactor K * E / e ^ 2) := by
      apply (tail_volume fi nf pe).trans
      exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right cost pe.le).trans_eq
        (by rw [div_div, sq e]; rfl))
    have tail := tail_volume ii nm pn
    rw [total] at tail
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add ((measure_toMeasurable U).trans_le area) tail)
  · unfold D
    rw [integral_const_mul, integral_const_mul, total]
    apply le_of_eq
    field_simp
  intro p out band z same time g j D₁ D₂ first second
  have low : f p ≤ e := le_of_not_ge fun h => out (Or.inl (subset_toMeasurable volume U h))
  exact slab_fit c hl opt hk h nt pn hp small pe se room fit big same time (start p low band)
    (rebase F p.2) first second (le_of_not_ge fun h => out (Or.inr h))

end SquarePacking.SquareCovering.Sharp
