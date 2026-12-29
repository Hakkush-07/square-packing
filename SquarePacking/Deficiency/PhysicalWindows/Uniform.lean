module

public import SquarePacking.Deficiency.PhysicalWindows.Thresholds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single choice of long profiles at arbitrary accuracy -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {α ι : Type} {tile : ι → UnitSquare} {δ l : ℝ}

/-- The scaled weight and the complete translated potential are used
even at points whose short tube exceeds the local cost threshold. -/
def shortFamily (F : Flows tile δ l) (w : ℝ → ℝ) (U H B ξ b : ℝ) :=
  family F (fun y => w (y / U)) U H (U - 12) (∫ z, w z) (B / U) ξ b

structure Weight (w : ℝ → ℝ) (γ ε : ℝ) : Prop where
  positive : 0 < γ
  narrow : γ ≤ 1 / 10
  smooth : ContDiff ℝ 2 w
  range : ∀ x, w x ∈ Icc 0 1
  support : ∀ x ∉ Icc γ (1 - γ), w x = 0
  mass : 1 - 5 * γ ≤ ∫ z, w z
  margin : 4 + ε / 2 ≤ (1 - 5 * γ) * (4 + ε)

def within [Fintype α] (T : α → Tube tile δ) (R : α → Work) (F : Flows tile δ l)
    (w : ℝ → ℝ) (r W U B ξ b M k E T₀ ε : ℝ) :=
  ∀ {H cap ν μ : ℝ}, T₀ ≤ H → 0 ≤ cap → cap * U ≤ k * b → ν ≤ μ →
    budget T R (shortFamily F w U H B ξ b) l r W U H M cap ν μ E ≤ ENNReal.ofReal (4 + ε)

/-- This is uniform over the choices of thresholds, caps and long
enough step lengths. In particular no subsequence of profiles has
to be chosen separately for a new cap. -/
theorem uniform {ε k ξ : ℝ} (pe : 0 < ε) (pk : 0 < k) (px : 0 < ξ) :
    ∃ (w : ℝ → ℝ) (γ B M₀ : ℝ), Weight w γ ε ∧ 0 < B ∧ 0 < M₀ ∧
    ∀ M ≥ M₀, ∃ K J A ρ η D h a T₀ : ℝ, 0 < a ∧ 0 < T₀ ∧
    ∀ {n : ℕ} {L δ l r U W b β E : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < E → P.waste ≤ E → l + 5 ≤ r → 0 < δ → δ ≤ a →
      T₀ ≤ W → T₀ ≤ U → 0 ≤ b → b ≤ a * δ → β ≤ a * δ →
      Spans.Launch K J A ρ ξ D h γ β W δ ∧ 2 * β ≤ U ∧ δ ≤ slopeCutoffAngle ∧
      ∀ {α : Type} [Fintype α] (T : α → Tube P.pinwheelCompletion δ),
        Rails T l r U K J A ρ ξ D h → (∀ i, (1 - 5 * γ) * W ≤ (T i).M) →
        ∃ R : α → Work, profiles T R l r K ρ η ∧
          ∀ F : Flows P.pinwheelCompletion δ l, within T R F w r W U B ξ b M k E T₀ ε := by
  obtain ⟨γ, pg, narrow, margin⟩ := taper pe
  have pc : 0 < 1 - 5 * γ := by linarith
  obtain ⟨w, cw, range, supp, mass⟩ := smooth_weight pg narrow
  let m := ∫ z, w z
  have pm : 0 < m := pc.trans_le mass
  obtain ⟨B, V, pB, pv, step⟩ := physical_steps cw range supp pm
  obtain ⟨K, J, A, Z, C, Y, _, _, _, pz, pC, py, fix⟩ := physical_fixed
  obtain ⟨q, p, N, M₀, pq, pp, pn, pm₀, price⟩ := prices pk pz py pe margin
  refine ⟨w, γ, B, M₀, ⟨pg, narrow, cw, range, supp, mass, margin⟩, pB, pm₀, ?_⟩
  intro M large
  have pM := pm₀.trans_le large
  obtain ⟨τ, ρ, η, κ, acc, _, init⟩ := fix (by positivity : 0 < ε / 16) px
  obtain ⟨D, pd, data⟩ := controls K J A ρ γ
  obtain ⟨h, ph, choose⟩ := init D pd
  obtain ⟨e, pos, apply⟩ := choose (mul_pos pm px) pv pM pn pk pp
  obtain ⟨a, T₀, pa, pt, sizes⟩ := thresholds (B := B) q data pg narrow
    acc.split acc.trim px ph pC pn pos
  refine ⟨K, J, A, ρ, η, D, h, a, T₀, pa, pt, ?_⟩
  intro n L δ l r U W b β E P hl pE waste time hp small wide big nb short tol
  have g := sizes hp small wide big (le_refl T₀) short tol
  refine ⟨g.launch, g.space, g.angle, ?_⟩
  intro α _ T rails long
  obtain ⟨R, chosen, joint⟩ := apply P hl hp g.angle g.small g.inverse time T rails
  refine ⟨R, chosen, ?_⟩
  intro F H cap ν μ height nc bound order
  have s := sizes hp small wide big height short tol
  let S := shortFamily F w U H B ξ b
  have pattern : Pattern S U H b (m * ξ) V N C e := by
    have form (d z) := step (ξ := ξ) P.pinwheelCompletion s.wide s.margin
      s.duration nb s.relative s.cap s.slope s.gap
      d z (rebase (F d) z.2)
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun d z => (form d z).1, fun d z => (form d z).2⟩
  have hs : δ ≤ Real.pi / 8 := by
    have lim := g.angle
    unfold slopeCutoffAngle at lim
    linarith [Real.pi_pos]
  have test : ContDiff ℝ 1 (fun y => w (y / U)) :=
    (show ContDiff ℝ 1 w from cw.of_le (by norm_num)).comp (contDiff_id.div_const U)
  have meas (d) : Measurable (fun z => charge (S d z) M cap) :=
    charge_measurable (P.pinwheelCompletion_disjoint hl hl) hp hs F test ..
  have main := joint.average rails hl hp hs pz pattern (m := m) (fun _ _ => rfl)
    meas order nc bound pq s.steps
  have nd := density_nn
  have nf := fee_nn pp pk pn py pM
  exact normalized pc (pt.trans_le wide) pq pE waste (P.waste_nonneg hl hl) pz
    (by positivity) long mass (price M large) main

end SquarePacking.Deficiency.PhysicalWindows
