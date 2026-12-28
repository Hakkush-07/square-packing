module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonPairs
public import SquarePacking.WastedSpace.SharpWaste.SeparatedPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Putting a restricted pair measure in the row coordinates

Both marginals inherit the same bound after a restriction and a
rotation of the board. No density is needed on the space of pairs.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {μ : Measure Point} {X Y : Point → Point} {B : ℝ≥0∞} {A : Set Point}
    {F : Point → Point}

theorem restrict_coordinate (mx : Measurable X)
    (cx : μ.map X ≤ B • volume) (f : MeasurePreserving F volume volume) (A : Set Point) :
    (μ.restrict A).map (F ∘ X) ≤ B • volume := by
  rw [← Measure.map_map f.measurable mx]
  have a := (Measure.map_mono (Measure.restrict_le_self (μ := μ) (s := A)) mx).trans cx
  apply (Measure.map_mono a f.measurable).trans_eq
  rw [Measure.map_smul _ f.measurable.aemeasurable,f.map_eq]

def PairLimit (q : Point → ℝ) (valid : Point → Prop) (D : ℝ) (loss : ℝ≥0∞) :=
  ∀ {ν : Measure (Point × Point)} {B : ℝ≥0∞},
    ν.map Prod.fst ≤ B • volume → ν.map Prod.snd ≤ B • volume →
    (∀ᵐ z ∂ν, valid z.1 ∧ valid z.2 ∧ z.2.1 = z.1.1 ∧ |z.2.2 - z.1.2| ≤ D) →
    (∫⁻ z, ENNReal.ofReal |q z.1 - q z.2| ∂ν) ≤ 2 * B * loss

theorem push_pair {q : Point → ℝ} {valid : Point → Prop} {D : ℝ} {loss : ℝ≥0∞}
    (limit : PairLimit q valid D loss) (mq : Measurable q)
    (mx : Measurable X) (my : Measurable Y)
    (cx : μ.map X ≤ B • volume) (cy : μ.map Y ≤ B • volume)
    (f : MeasurePreserving F volume volume) (inj : Function.Injective (F ∘ X))
    (good : ∀ᵐ z ∂μ.restrict A, valid (F (X z)) ∧ valid (F (Y z)) ∧
      (F (Y z)).1 = (F (X z)).1 ∧ |(F (Y z)).2 - (F (X z)).2| ≤ D) :
    (∫⁻ z in A, ENNReal.ofReal |q (F (Y z)) - q (F (X z))| ∂μ) ≤ 2 * B * loss := by
  let P := fun z => (F (X z),F (Y z))
  have mp : Measurable P := (f.measurable.comp mx).prodMk (f.measurable.comp my)
  have a : ((μ.restrict A).map P).map Prod.fst ≤ B • volume := by
    rw [Measure.map_map measurable_fst mp]
    exact restrict_coordinate mx cx f _
  have b : ((μ.restrict A).map P).map Prod.snd ≤ B • volume := by
    rw [Measure.map_map measurable_snd mp]
    exact restrict_coordinate my cy f _
  have emb := mp.measurableEmbedding (show Function.Injective P from
    fun _ _ e => inj (congrArg Prod.fst e))
  have h := limit a b (by rw [emb.ae_map_iff]; exact good)
  have m : Measurable (fun z : Point × Point => ENNReal.ofReal |q z.1 - q z.2|) :=
    (continuous_abs.measurable.comp ((mq.comp measurable_fst).sub
      (mq.comp measurable_snd))).ennreal_ofReal
  rw [lintegral_map m mp] at h
  simpa only [P,abs_sub_comm (q (F (X _)))] using h

theorem coords_spacing {L : ℝ} (d : TransportDirection) {x y : Point} (e : y.1 = x.1) :
    (coords L d y).1 = (coords L d x).1 ∧
      |(coords L d y).2 - (coords L d x).2| = |y.2 - x.2| := by
  cases d
  · exact ⟨e,rfl⟩
  exact ⟨e,by change |L - y.2 - (L - x.2)| = _
              rw [sub_sub_sub_cancel_left,abs_sub_comm]⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
