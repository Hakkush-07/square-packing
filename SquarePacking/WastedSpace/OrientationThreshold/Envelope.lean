module

public import SquarePacking.WastedSpace.GridThreshold.SmoothedMixed
public import SquarePacking.Fourier.DetectorConcentration
public import SquarePacking.Transport.JointFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral bounds along the two families of trajectories

A label majorant controls the density after multiplication by the flow
Jacobian. Opposite majorants interact with constant one. On discarded
labels the variation of the velocity pays for Jacobian distortion.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open TransverseFlow

variable {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s}
  {X Y : Point → ℝ} {A B : ℝ}

def Controls (F : TransverseFlow v s) (X : Point → ℝ) (A : ℝ) : Prop :=
  ∃ Q : ℝ → ℝ≥0∞, Measurable Q ∧ (∫⁻ l, Q l) ≤ ENNReal.ofReal A ∧
    ∀ p, ENNReal.ofReal (F.jacobian p.2 (F.label p)) * ENNReal.ofReal (X p) ≤ Q (F.label p)

theorem Controls.add (x : Controls F X A) (y : Controls F Y B) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Controls F (fun p => X p + Y p) (A + B) := by
  obtain ⟨U,mU,iU,bU⟩ := x
  obtain ⟨V,mV,iV,bV⟩ := y
  refine ⟨fun l => U l + V l,mU.add mV,?_,fun p => ?_⟩
  · rw [lintegral_add_left mU, ENNReal.ofReal_add ha hb]
    exact add_le_add iU iV
  apply le_trans (mul_le_mul_right (ENNReal.ofReal_add_le ..) _)
  rw [mul_add]
  exact add_le_add (bU _) (bV _)

theorem Controls.weaken (x : Controls F X A) (h : ∀ p, Y p ≤ X p) (c : A ≤ B) :
    Controls F Y B := by
  obtain ⟨U,m,i,b⟩ := x
  exact ⟨U,m,i.trans (ENNReal.ofReal_le_ofReal c),fun p =>
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (h p)) _).trans (b p)⟩

theorem Controls.product {f : Point → ℝ} {t u : ℝ}
    {V : TransverseFlow (fun p => -f p) t}
    {H : TransverseFlow (fun p : Point => f p.swap) u}
    (x : Controls V X A) (y : Controls H Y B) (ha : 0 ≤ A)
    (hf : ContDiff ℝ 1 f) (small : ∀ p, ‖f p‖ ≤ 1 / 2) :
    (∫⁻ p : Point, ENNReal.ofReal (X p) * ENNReal.ofReal (Y p.swap)) ≤
      ENNReal.ofReal (A * B) := by
  obtain ⟨U,mU,iU,bU⟩ := x
  obtain ⟨W,mW,iW,bW⟩ := y
  rw [ENNReal.ofReal_mul ha]
  apply le_trans _ (mul_le_mul iU iW bot_le bot_le)
  exact V.lintegral_weighted_product_le H hf (k := 1 / 2) (by norm_num)
    (by intro p; simpa using small p) (X := fun p => ENNReal.ofReal (X p))
    (Y := fun p => ENNReal.ofReal (Y p.swap)) mU mW bU (fun p => bW p.swap)

theorem Controls.transverse {g : Point → ℝ} (F : TransverseFlow v s)
    (cv : ContDiff ℝ 1 v) (cg : ContDiff ℝ 1 g)
    (bound : (∫⁻ p, ENNReal.ofReal |transverseDerivative g p|) ≤ ENNReal.ofReal A) :
    Controls F (fun p => |transverseDerivative (F.predictedLift g) p|) A := by
  have m := (continuous_transverseDerivative cg).abs.measurable.ennreal_ofReal
  refine ⟨_,F.measurable_weightedCost cv m,(F.lintegral_weightedCost cv m).trans_le bound,?_⟩
  intro p
  simpa only [F.position_label] using F.weighted_transverse_derivative_le cv cg p.2 (F.label p)

/-- A fixed exceptional set of labels and an ordinary integral along each
surviving trajectory suffice for the same weighted estimate. -/
theorem controls_of_paths (F : TransverseFlow v s) (cv : ContDiff ℝ 1 v)
    {G : Set ℝ} (m : MeasurableSet G) (exc : volume G ≤ ENNReal.ofReal A)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {C : ℝ} (hc : 0 ≤ C)
    (var : (∫⁻ p, ENNReal.ofReal |transverseDerivative v p|) ≤ ENNReal.ofReal B)
    {w : Point → ℝ≥0∞} (mw : Measurable w) (iw : (∫⁻ p, w p) ≤ ENNReal.ofReal C)
    (cap : ∀ p, X p ≤ 2)
    (jac : ∀ l ∉ G, ∀ t, 1 / 2 ≤ F.jacobian t l ∧ F.jacobian t l ≤ 2)
    (good : ∀ p, F.label p ∉ G →
      ENNReal.ofReal (X p) ≤ 8 * ∫⁻ t, w (F.position t (F.label p), t)) :
    Controls F X (2*(A+B) + 32*C) := by
  let D := fun p => ENNReal.ofReal |transverseDerivative v p|
  have md : Measurable D := (continuous_transverseDerivative cv).abs.measurable.ennreal_ofReal
  let R := G.indicator (fun _ => (1 : ℝ≥0∞))
  have mr : Measurable R := measurable_const.indicator m
  let Q := fun l => 2 * (R l + F.weightedCost D l) + 32 * F.weightedCost w l
  have m1 := mr.add (F.measurable_weightedCost cv md)
  refine ⟨Q,(measurable_const.mul m1).add
    (measurable_const.mul (F.measurable_weightedCost cv mw)),?_,?_⟩
  · unfold Q
    rw [lintegral_add_left (f := fun l => 2 * (R l + F.weightedCost D l))
      (measurable_const.mul m1),
      lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num),
      lintegral_add_left mr]
    unfold R
    rw [lintegral_indicator m,setLIntegral_const,one_mul,
      F.lintegral_weightedCost cv md,F.lintegral_weightedCost cv mw,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32), ENNReal.ofReal_add ha hb]
    norm_num
    exact add_le_add (mul_le_mul_right (add_le_add exc var) _) (mul_le_mul_right iw _)
  intro p
  let l := F.label p
  by_cases h : l ∈ G
  · apply le_add_right
    have j : ENNReal.ofReal (F.jacobian p.2 l) ≤ R l + F.weightedCost D l := by
      unfold R
      rw [indicator_of_mem h,← ENNReal.ofReal_one]
      refine le_trans ?_ (add_le_add le_rfl (F.jacobian_deviation_le cv p.2 l))
      rw [← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (F.jacobian p.2 l - 1)])
    rw [mul_comm]
    exact mul_le_mul (by simpa using ENNReal.ofReal_le_ofReal (cap p)) j bot_le bot_le
  apply le_add_left
  have q := F.trajectory_cost_le_two w (fun t => (jac l h t).1)
  apply (mul_le_mul (ENNReal.ofReal_le_ofReal (jac l h p.2).2)
    ((good p h).trans (mul_le_mul_right q _)) bot_le bot_le).trans
  norm_num [← mul_assoc,l]

end SquarePacking.WastedSpace.OrientationThreshold
