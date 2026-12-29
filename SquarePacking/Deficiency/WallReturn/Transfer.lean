module

public import SquarePacking.Deficiency.WallPotential
public import SquarePacking.WastedSpace.SharpWaste.Spans.Partner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of nonnegative costs on a fixed horizontal span

Enlarge the height interval by one step. Keep the horizontal ends
fixed and pay separately for the two side strips and the Jacobian. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallReturn

open WastedSpace.SharpWaste

open Spans PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ l : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c A cap : ℝ} {f : Point → ℝ}

theorem continuous_advance
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ))) (h : ℝ) :
    Continuous (advance F d h) := by
  have cl : Continuous (F d).label := continuous_iff_continuousAt.mpr
    fun p => ((F d).hasFDerivAt_label hv p).continuousAt
  exact ((F d).continuous_position.comp
    ((continuous_snd.add continuous_const).prodMk cl)).prodMk (continuous_snd.add continuous_const)

theorem undo (F : Flows tile δ l) (d : TransportDirection) (h : ℝ) (z : Point) :
    advance F d (-h) (advance F d h z) = z := by
  simp only [advance,(F d).label_position,add_neg_cancel_right]
  exact Prod.ext ((F d).position_label z) rfl

def flux (_F : Flows tile δ l) (d : TransportDirection) (h : ℝ) :=
  ENNReal.ofReal |h| * ∫⁻ t, lineFlux (d.sectionVelocity (capVelocity tile δ)) t

theorem shifted
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    {q : Point → ℝ≥0∞} (mq : Measurable q) (bound : ∀ z, q z ≤ ENNReal.ofReal cap) (h : ℝ) :
    (∫⁻ z, q (advance F d h z)) ≤ (∫⁻ z, q z) + ENNReal.ofReal cap * flux F d h := by
  have m : Measurable (fun z => q (advance F d h z)) :=
    mq.comp (continuous_advance hv h).measurable
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ m.aemeasurable,
    lintegral_prod_symm _ mq.aemeasurable]
  exact moved_cost (F d) hv (fun t x => q (x,t)) (fun _ _ => bound _) h

def side (y t D : ℝ) := Icc y (y+D) ∪ Icc (t-D) t

theorem side_size (y t D : ℝ) :
    volume (side y t D) ≤ 2 * ENNReal.ofReal D := by
  apply (measure_union_le _ _).trans
  rw [Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_sub_cancel,two_mul]

def fee (F : Flows tile δ l) (d : TransportDirection) (h A cap : ℝ) (B : Set ℝ) :=
  ENNReal.ofReal cap * flux F d h +
    ENNReal.ofReal cap * (2 * ENNReal.ofReal (A * |h|) * volume B)

theorem transfer
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (na : 0 ≤ A) (speed : ∀ p, |d.sectionVelocity (capVelocity tile δ) p| ≤ A)
    {q : Point → ℝ≥0∞} (mq : Measurable q) (bound : ∀ z, q z ≤ ENNReal.ofReal cap)
    {I J B : Set ℝ} (mi : MeasurableSet I) (mj : MeasurableSet J) (ib : I ⊆ B)
    (next : ∀ x ∈ I, x + h ∈ J) :
    (∫⁻ z in Icc y t ×ˢ I, q (advance F d h z)) ≤
      (∫⁻ z in Icc y t ×ˢ J, q z) + fee F d h A cap B := by
  let Z := Icc y t ×ˢ J
  let S := side y t (A * |h|) ×ˢ I
  have mz : MeasurableSet Z := measurableSet_Icc.prod mj
  have ms : MeasurableSet S := (measurableSet_Icc.union measurableSet_Icc).prod mi
  have cost := shifted (F := F) hv (mq.indicator mz)
    (fun z => indicator_le (fun x _ => bound x) z) h
  rw [lintegral_indicator mz] at cost
  have sc : (∫⁻ z, S.indicator (fun _ => ENNReal.ofReal cap) z) ≤
      ENNReal.ofReal cap * (2 * ENNReal.ofReal (A * |h|) * volume B) := by
    rw [lintegral_indicator ms,setLIntegral_const]
    unfold S
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact mul_le_mul_right (mul_le_mul' (side_size ..) (measure_mono ib)) _
  rw [fee,← add_assoc]
  apply le_trans _ (add_le_add cost sc)
  rw [← lintegral_add_right _ (measurable_const.indicator ms)]
  apply le_trans _ (setLIntegral_le_lintegral (Icc y t ×ˢ I) _)
  apply setLIntegral_mono' (measurableSet_Icc.prod mi)
  intro z hz
  by_cases m : z ∈ S
  · rw [indicator_of_mem m]
    exact (bound _).trans le_add_self
  have out : z.1 ∉ side y t (A * |h|) := fun k => m ⟨k,hz.2⟩
  have lo : y + A * |h| < z.1 := lt_of_not_ge fun a => out (.inl ⟨hz.1.1,a⟩)
  have hi : z.1 < t - A * |h| := lt_of_not_ge fun a => out (.inr ⟨a,hz.1.2⟩)
  have dist : |(advance F d h z).1 - z.1| ≤ A * |h| := travel (F d) na speed z.2 z.1 h
  have mem : advance F d h z ∈ Z :=
    ⟨⟨by linarith [(abs_le.mp dist).1],by linarith [(abs_le.mp dist).2]⟩,next _ hz.2⟩
  rw [indicator_of_mem mem]
  exact le_self_add

end SquarePacking.Deficiency.WallReturn
