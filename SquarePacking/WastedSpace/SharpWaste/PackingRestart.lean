module

public import SquarePacking.WastedSpace.SharpWaste.PackingFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The restart loss for a square packing

Apply the material partition in either coordinate direction with
the actual capped velocity and the actual holes. A sufficiently
wide starting interval stays wide for the entire time horizon.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Restart

theorem direction_density_mass {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (d : TransportDirection) :
    let w := windowDensity P.pinwheelCompletion ∘ d.physical
    Integrable w ∧ (∫ p, w p) = (diskArea 200).toReal * P.waste := by
  obtain ⟨iw, mass⟩ := window_density_mass P hl
  cases d with
  | vertical => exact ⟨iw, mass⟩
  | horizontal =>
    refine ⟨?_, (integral_prod_swap _).trans mass⟩
    rw [Measure.volume_eq_prod] at iw ⊢
    exact Measure.measurePreserving_swap.integrable_comp_of_integrable iw

/-- Uniform finite form of the reset estimate. The charge at an affected end
is allowed to use any live section of that piece. -/
theorem packing_restart :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ U e N s r a b : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → 0 < U → 0 < e → 0 < N →
      C * N * e ≤ 1 / 4 → s ≤ r → ∀ m : ℕ, b - a = m * U →
      let E := (diskArea 200).toReal * P.waste
      3 * U + C * E ≤ b - a → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity P.pinwheelCompletion δ)
      let w := windowDensity P.pinwheelCompletion ∘ d.physical
      ∃ (F : TransverseFlow v s) (D : System) (ps : List Piece) (es : List Event),
        D.wall = F.sectionEquiv ∧ D.cost = swept F w ∧ D.U = U ∧ D.B = N * (e * U) ∧
        D.finish = r ∧ fresh D s a b ps ∧ ps.length = m ∧ Schedule D s ps es ∧
        es.length * (N * (e * U)) ≤ E ∧
        ∀ {K : ℝ}, 0 ≤ K → ∀ charge : Event → Piece → ℝ,
        (∀ ev ∈ es, ∀ p ∈ ev.ends, ∃ t, live D t p ∧
          charge ev p ≤ 2 * K * e * (F.position t p.right - F.position t p.left)) →
        loss es charge ≤ 25 * K * E / N := by
  obtain ⟨C, hc, control⟩ := packing_flow
  refine ⟨C, hc, ?_⟩
  intro n L P hl δ U e N s r a b hp hs hu he hn small st m init E wide d v w
  let tile := P.pinwheelCompletion
  obtain ⟨cv, grad, flow⟩ := control tile (P.pinwheelCompletion_disjoint hl hl) hp hs d
  obtain ⟨F⟩ := flow s
  obtain ⟨iw, total⟩ := direction_density_mass P hl d
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have gv (p) : |transverseDerivative v p| ≤ C * w p :=
    (grad p).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hc.le)
  have ab : a ≤ b := sub_nonneg.mp ((by positivity : 0 ≤ (m : ℝ) * U).trans_eq init.symm)
  have span (t) (ht : t ∈ Icc s r) : 3 * U ≤ F.position t b - F.position t a := by
    have le : |F.position t b - F.position t a - (b - a)| ≤ C * E := by
      have bound := (swept_distortion F cv cw gv ab ht.1).trans
        (mul_le_mul_of_nonneg_left ((swept_total F cw iw nw ab ht.1).trans_eq total) hc.le)
      rwa [F.initial, F.initial] at bound
    linarith [(abs_le.mp le).1]
  have scale : C * (N * (e * U)) ≤ U / 4 := by
    linarith only [mul_le_mul_of_nonneg_right small hu.le]
  let D := flowSystem F cv cw nw hc.le gv hu (mul_pos hn (mul_pos he hu)) scale r
  obtain ⟨ps, es, first, len, run, count, pay⟩ :=
    flow_partition v w F cv cw iw nw hc.le gv hu he hn scale st m init span
  refine ⟨F, D, ps, es, rfl, rfl, rfl, rfl, rfl, first, len, run, count.trans_eq total, ?_⟩
  intro K hk charge cap
  exact (pay hk charge cap).trans_eq (by rw [total])

end SquarePacking.WastedSpace.SharpWaste
