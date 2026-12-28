module

public import SquarePacking.WastedSpace.SharpWaste.Spans.DropDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One area density for both displacements

Only the endpoint error is counted twice. The two drops are
charged together to the same moving variation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {v q : Point → ℝ} {u A D K : ℝ} {w E : Point → ℝ≥0∞}
    {G : TransverseFlow v u} {V : ℝ → ℝ → ℝ} {χ ψ φ : ℝ → ℝ} {h : ℝ}

def endpointPrice (area lines flux : ℝ≥0∞) (K A D p : ℝ) :=
  area + ((ENNReal.ofReal (2 * (A * p)) + ENNReal.ofReal (2 * D)) * lines +
    (area + ENNReal.ofReal K * (ENNReal.ofReal p * flux)))

variable {area lines flux : ℝ≥0∞}

theorem bulk_plane (me : Measurable E) :
    bulk (fun t x => E (x,t)) = ∫⁻ z, E z := by
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ me.aemeasurable]
  rfl

theorem endpoint_cost_bound (me : Measurable E) (ce : (∫⁻ z, E z) ≤ area)
    (le : ∀ z : Point, above V q z.2 z.1 ≤ E z)
    (cw : (∫⁻ z, w z) ≤ lines) (cf : (∫⁻ t, lineFlux v t) ≤ flux) (K A D h : ℝ) :
    pairError V q v (fun t x => E (x,t)) w K A D h ≤ endpointPrice area lines flux K A D |h| := by
  have b : bulk (above V q) ≤ area :=
    (bulk_mono (b := fun t x => E (x,t)) (fun t x => le (x,t))).trans ((bulk_plane me).trans_le ce)
  unfold pairError endpointPrice
  rw [bulk_plane me]
  gcongr

def Pays (q : Point → ℝ) (V : ℝ → ℝ → ℝ) (χ ψ φ : ℝ → ℝ) (D h : ℝ)
    (E F : Point → ℝ≥0∞) :=
  ∀ x t y slack, χ x = 1 →
    (ψ t = 1 ∧ |y - (t+h)| ≤ D ∨ φ t = 1 ∧ |y - (t + -h)| ≤ D) →
    ENNReal.ofReal (q (x, t) - V t x) ≤ E (x, t) + ENNReal.ofReal slack →
    2 * ENNReal.ofReal (q (x, t) - q (x, y)) ≤ F (x, t) + 2 * ENNReal.ofReal slack

theorem paid_drops (hor : Controlled q w) (vert : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap))
    (na : 0 ≤ A) (vel : ∀ z, |v z| ≤ A)
    (cv : ContDiff ℝ 1 v) (mv : Measurable (Function.uncurry V))
    (mq : Measurable q) (me : Measurable E) (mw : Measurable w)
    (c : Cut χ) (a : Cut ψ) (b : Cut φ)
    (cap : ∀ t x, V t x ≤ K) (pos : ∀ z, 0 ≤ q z) (nd : 0 ≤ D)
    (ce : (∫⁻ z, E z) ≤ area) (le : ∀ z : Point, above V q z.2 z.1 ≤ E z)
    (cw : (∫⁻ z, w z) ≤ lines) (cf : (∫⁻ t, lineFlux v t) ≤ flux)
    {charge : ℝ≥0∞} (cost : tested V G χ ψ h + tested V G χ φ (-h) ≤ charge) :
    ∃ F : Point → ℝ≥0∞, Measurable F ∧
      (∫⁻ z, F z) ≤ charge + 4 * endpointPrice area lines flux K A D |h| ∧
      Pays q V χ ψ φ D h E F := by
  let left := dropDensity V G q χ ψ E w A D h
  let right := dropDensity V G q χ φ E w A D (-h)
  have one : Measurable left := density_measurable cv mv mq me mw c a A D h
  have two : Measurable right := density_measurable cv mv mq me mw c b A D (-h)
  refine ⟨fun z => left z + right z,one.add two,?_,?_⟩
  · rw [lintegral_add_left one]
    have first := density_integral (G := G) cv mv mq me mw c a cap pos na nd h
    have last := density_integral (G := G) cv mv mq me mw c b cap pos na nd (-h)
    apply (add_le_add first last).trans
    rw [add_add_add_comm]
    apply add_le_add cost
    have k := endpoint_cost_bound me ce le cw cf K A D
    have m := k (-h)
    rw [abs_neg] at m
    apply (add_le_add (mul_le_mul_right (k h) 2) (mul_le_mul_right m 2)).trans_eq
    ring
  intro x t y slack gate active hi
  rcases active with ⟨ha,near⟩|⟨hb,near⟩
  · exact (pay_step (G := G) hor vert na vel gate ha hi near).trans
      (add_le_add (le_add_right le_rfl) le_rfl)
  exact (pay_step (G := G) hor vert na vel gate hb hi near).trans
    (add_le_add (le_add_left le_rfl) le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Spans
