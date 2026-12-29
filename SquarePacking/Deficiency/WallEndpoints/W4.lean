module

public import SquarePacking.Deficiency.WallEndpoints.Pairs
public import SquarePacking.Deficiency.WallEndpoints.LabelScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-large-tilt estimate at the deficiency scales

The exceptional starting heights are chosen before restricting the
pair set to a span, an order, or a tilt band. They work simultaneously
for all signed displacements up to the test length. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Spans Filter

/-- W4 for any measurable selection of pairs. Both starting heights
must avoid X. No flatness, separation or Jacobian assumptions are
required of the selected set. -/
theorem w4 {a k ε η : ℝ} (pa : 0 < a) (sa : a ≤ 3 / 4) (nk : 0 ≤ k)
    (pe : 0 < ε) (tol : 0 < η) :
    ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
    ∀ {d : TransportDirection}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) (left e)),
    ∀ y ∈ Icc (-10 : ℝ) (L + 10), ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (η * (E / e)) ∧
      (∃ D, EntryBudget P.pinwheelCompletion δ d F (right L e) D ∧
        ∀ z ∈ Icc 0 L \ X, Safe F D y (1 / e ^ 2) (E ^ (-1 / 6 : ℝ))
          (1 / e ^ 2 * E ^ (-1 / 6 : ℝ)) z) ∧
      ∀ {S : Set Point} {h : ℝ}, MeasurableSet S → |h| ≤ 1 / e ^ 2 →
      let g := magnitude P.pinwheelCompletion δ (across d)
      let Z₁ := flight F y id
      let Z₂ := flight F y (fun t => t + h)
      (∀ z ∈ S, z.1 ∈ Icc (-10) (L + 10) ∧
        z.2 ∈ Icc 0 L \ X ∧ z.2 + h ∈ Icc 0 L \ X ∧
        g (Z₁ z) ∈ Icc (a * e) (k * e) ∧ g (Z₂ z) ∈ Icc (a * e) (k * e)) →
      (∫⁻ z in S, ENNReal.ofReal |g (Z₂ z) - g (Z₁ z)|) ≤
        ENNReal.ofReal (ε * P.waste / e ^ 2) := by
  obtain ⟨H, Y, e₀, _, big, p₀, compare⟩ := separated_pairs (α := a / 3)
    (by positivity) (by linarith) nk (B := 2) (by norm_num) (show 0 < ε / 6 by positivity)
  have py : 0 < Y := by linarith
  obtain ⟨C, _, prepare⟩ := paths py (by positivity : 0 < a / 3)
  obtain ⟨_, _, flow⟩ := packing_flow
  filter_upwards [label_scales p₀ H Y, ratio tol C] with E size width
  intro δ e n L P hl waste d F y hy
  obtain ⟨_, hp, hs, pu, su, large, cut, sq, pos, small, room, pad⟩ := size
  obtain ⟨start, entry, stop, _, sub⟩ := horizon hl e
  have sh : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at hs
    unfold slopeCutoffAngle at hs
    linarith [Real.pi_pos]
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp sh d).1
  obtain ⟨D, budget, _, good⟩ := prepare P hl waste hp hs start entry stop pu
    (by linarith only [su]) large cut F
  have pp : 0 < 1 / e ^ 2 := by positivity
  obtain ⟨X, ms, cx, keep⟩ := good y (sub hy) _ pp
  refine ⟨X, ms, cx.trans (ENNReal.ofReal_le_ofReal width),
    ⟨D, budget, fun z hz => (keep z hz.1 hz.2).1⟩, ?_⟩
  intro S h m ph g Z₁ Z₂ band
  have step := two_large_tilts (Y := Y) (a := a) (k := k) hl hp sh pu su py pe budget hv
    (sub hy) pp (by rw [sq]) (by
      dsimp only
      rw [sq]
      intro μ b mx my valid
      have pair := compare (sectionBoard P (across d)) hl hp hs pos small room mx my
      rw [show 3 * (a / 3) = a by ring] at pair
      exact pair valid) m ph
    (fun z hz => by rw [sq]; exact pad_at pos pad (band z hz).1)
    (fun z hz => keep _ (band z hz).2.1.1 (band z hz).2.1.2)
    (fun z hz => keep _ (band z hz).2.2.1.1 (band z hz).2.2.1.2)
  dsimp only at step
  rw [sq] at step
  exact step (fun z hz => (band z hz).2.2.2)

end SquarePacking.Deficiency.WallEndpoints
