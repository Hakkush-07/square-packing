module

public import SquarePacking.SquareCovering.Sharp.WindowMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restarting material windows in either direction of a cover -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open Restart Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r a b : ℝ}
  {d : TransportDirection}

theorem window_rate (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection) (p : Point) :
    |transverseDerivative (d.sectionVelocity (speed t L δ)) p| ≤
      40 * kernelVariation * K * density t L 200 (d.physical p) := by
  have j := variation_nonneg
  apply ((flow c hl h hp hs d).2.1 p).trans
  rw [show kernelVariation * (40 * (K * density t L 12 (d.physical p))) =
    40 * kernelVariation * K * density t L 12 (d.physical p) by ring]
  exact mul_le_mul_of_nonneg_left (density_mono t L (by norm_num) _) (by positivity)

/-- The threshold pays for every cut, including neighbors stopped before
their own trigger. The estimate holds for any choice of the material flow
so the same trajectories can also serve as the long windows. -/
theorem covering_restart :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ U e N s r a b : ℝ},
      Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
      0 < U → 0 < e → 0 < N → C * N * e ≤ 1 / 4 → s ≤ r → ∀ m : ℕ, b - a = m * U →
      let E := (diskArea 200).toReal * (n - L ^ 2 : ℝ)
      3 * U + C * E ≤ b - a → ∀ d : TransportDirection,
      let v := d.sectionVelocity (speed t L δ)
      let w := density t L 200 ∘ d.physical
      ∀ F : TransverseFlow v s,
      ∃ (D : System) (ps : List Piece) (es : List Event),
        D.wall = F.sectionEquiv ∧ D.cost = swept F w ∧ D.U = U ∧ D.B = N * (e * U) ∧
        D.finish = r ∧ fresh D s a b ps ∧ ps.length = m ∧ Schedule D s ps es ∧
        es.length * (N * (e * U)) ≤ E ∧
        ∀ {K : ℝ}, 0 ≤ K → ∀ charge : Event → Piece → ℝ,
        (∀ ev ∈ es, ∀ p ∈ ev.ends, ∃ u, live D u p ∧
          charge ev p ≤ 2 * K * e * (F.position u p.right - F.position u p.left)) →
        loss es charge ≤ 25 * K * E / N := by
  obtain ⟨A, ha, control⟩ := mass_control
  let C := 40 * kernelVariation * A + 1
  have j := variation_nonneg
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  intro n t L δ U e N s r a b c hl hp hs hu he hn small st m init E wide d v w F
  have h := control hl c
  have cv := (flow c hl h hp hs d).1
  have cw : Continuous w := (continuous_density t L 200).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  obtain ⟨ii, eq⟩ := density_integral c hl 200
  have iw : Integrable w := (physical_preserves d).integrable_comp_of_integrable ii
  have total : (∫ p, w p) = E :=
    ((physical_preserves d).integral_comp (physical_emb d) _).trans eq
  have gv (p) : |transverseDerivative v p| ≤ C * w p :=
    (window_rate c hl ha.le h hp hs d p).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (nw p))
  have ab : a ≤ b := sub_nonneg.mp ((by positivity : 0 ≤ (m : ℝ) * U).trans_eq init.symm)
  have span (u) (hu : u ∈ Icc s r) : 3 * U ≤ F.position u b - F.position u a := by
    have le := (swept_distortion F cv cw gv ab hu.1).trans
      (mul_le_mul_of_nonneg_left ((swept_total F cw iw nw ab hu.1).trans_eq total) hc.le)
    rw [F.initial, F.initial] at le
    linarith only [wide, (abs_le.mp le).1]
  have scale : C * (N * (e * U)) ≤ U / 4 := by
    linarith only [mul_le_mul_of_nonneg_right small hu.le]
  let D := flowSystem F cv cw nw hc.le gv hu (mul_pos hn (mul_pos he hu)) scale r
  obtain ⟨ps, es, first, len, run, count, pay⟩ :=
    flow_partition v w F cv cw iw nw hc.le gv hu he hn scale st m init span
  refine ⟨D, ps, es, rfl, rfl, rfl, rfl, rfl, first, len, run, count.trans_eq total, ?_⟩
  intro K hk charge cap
  exact (pay hk charge cap).trans_eq (by rw [total])

end SquarePacking.SquareCovering.Sharp
