module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A density that pays for any eligible jump of one sign

The high endpoint discrepancy costs the given area density and
one constant slack. The latter is only used on actual jumps.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {v q : Point → ℝ} {u A D K : ℝ} {w E : Point → ℝ≥0∞}
    {G : TransverseFlow v u} {V : ℝ → ℝ → ℝ} {χ ψ φ : ℝ → ℝ} {h : ℝ}

def dropDensity (V : ℝ → ℝ → ℝ) (G : TransverseFlow v u) (q : Point → ℝ)
    (χ ψ : ℝ → ℝ) (E w : Point → ℝ≥0∞) (A D h : ℝ) (z : Point) :=
  dropAt V G χ ψ h z.2 z.1 + 2 * (E z + (nearCost w A D h z.2 z.1 +
    above V q (z.2+h) (move G z.2 (z.2+h) z.1)))

theorem pay_step (hor : Controlled q w) (vert : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap))
    (na : 0 ≤ A) (vel : ∀ z, |v z| ≤ A) {t x y slack : ℝ}
    (gate : χ x = 1) (active : ψ t = 1)
    (hi : ENNReal.ofReal (q (x, t) - V t x) ≤ E (x, t) + ENNReal.ofReal slack)
    (near : |y - (t + h)| ≤ D) :
    2 * ENNReal.ofReal (q (x, t) - q (x, y)) ≤
      dropDensity V G q χ ψ E w A D h (x, t) + 2 * ENNReal.ofReal slack := by
  let H := fun a b => if a = t ∧ b = x then ENNReal.ofReal (q (x, t) - q (x, y)) else 0
  have p : Pairs q V χ ψ h D H (fun a b => E (b,a) + ENNReal.ofReal slack) := by
    intro a b nz
    obtain ⟨rfl,rfl⟩ : a = t ∧ b = x := by
      by_contra bad
      exact nz (ite_eq_right bad)
    exact ⟨gate,active,hi,y,near,(ite_eq_left ⟨rfl,rfl⟩).le⟩
  have k := p.step (G := G) hor vert na vel t x
  simp only [H,ite_true,and_self] at k
  unfold dropDensity
  apply k.trans_eq
  dsimp only
  ring

theorem above_measurable (mv : Measurable (Function.uncurry V)) (mq : Measurable q) :
    Measurable (Function.uncurry (above V q)) :=
  (mv.sub (mq.comp measurable_swap)).ennreal_ofReal

theorem density_measurable (cv : ContDiff ℝ 1 v) (mv : Measurable (Function.uncurry V))
    (mq : Measurable q) (me : Measurable E) (mw : Measurable w) (c : Cut χ) (a : Cut ψ)
    (A D h : ℝ) : Measurable (dropDensity V G q χ ψ E w A D h) := by
  have ml : Measurable G.label :=
    (continuous_iff_continuousAt.mpr fun z => (G.hasFDerivAt_label cv z).continuousAt).measurable
  have mx : Measurable (fun z : Point => move G z.2 (z.2+h) z.1) :=
    G.continuous_position.measurable.comp ((measurable_snd.add_const h).prodMk ml)
  have d := (measurable_drop (G := G) cv mv c a h).comp measurable_swap
  have b := (above_measurable mv mq).comp ((measurable_snd.add_const h).prodMk mx)
  exact d.add (measurable_const.mul (me.add (((near_measurable mw A D h).comp
    measurable_swap).add b)))

theorem density_integral (cv : ContDiff ℝ 1 v) (mv : Measurable (Function.uncurry V))
    (mq : Measurable q) (me : Measurable E) (mw : Measurable w) (c : Cut χ) (a : Cut ψ)
    (cap : ∀ t x, V t x ≤ K) (pos : ∀ z, 0 ≤ q z) (na : 0 ≤ A) (nd : 0 ≤ D) (h : ℝ) :
    (∫⁻ z, dropDensity V G q χ ψ E w A D h z) ≤ tested V G χ ψ h +
      2 * pairError V q v (fun t x => E (x, t)) w K A D h := by
  have m := density_measurable (G := G) cv mv mq me mw c a A D h
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ m.aemeasurable]
  change bulk (fun t x => dropAt V G χ ψ h t x + 2 * (E (x, t) + (nearCost w A D h t x +
    above V q (t+h) (move G t (t+h) x)))) ≤ _
  have b : Measurable (Function.uncurry fun t x => E (x, t)) := me.comp measurable_swap
  rw [bulk_add (measurable_drop cv mv c a h),bulk_mul,bulk_add b,
    bulk_add (near_measurable mw A D h)]
  apply add_le_add le_rfl
  apply mul_le_mul_right
  apply add_le_add le_rfl
  exact add_le_add (near_total mw na nd h).le
    (moved_cost G cv (above V q) (fun t x => ENNReal.ofReal_le_ofReal
      ((sub_le_self _ (pos _)).trans (cap t x))) h)

end SquarePacking.WastedSpace.SharpWaste.Spans
