module

public import SquarePacking.SquareCovering.Sharp.WindowLaunch
public import SquarePacking.SquareCovering.Sharp.WindowDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The profile construction from a single fitted section -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {G : Finset ℤ} {S I : Finset Life} {Y : Batch e N} {σ : ↥I → ℝ}
    {P : ↥I → WindowProfile} {Q : ↥G → WindowProfile} {ν : ↥I → Measure ℝ}

/-- Scalar tests for a window of anchor width h, swept excess E,
anchor tilt integral Z, signed slope σ and initial phase error I. -/
def paymentTests (K C A δ γ ρ η κ E Z h σ I f : ℝ) :=
  let B := 2 * Z + A * E
  let H := I + C * E * (1 + h * (B + |σ|))
  10 ≤ γ * h ∧ 40 * kernelVariation * K * E ≤ γ * h ∧
    (1 + γ) * h * |σ| ≤ 1 / 8 ∧ B ≤ δ / 4 ∧
    rowChecks δ γ ρ η κ K E Z h σ f H

/-- An anchor may lie anywhere in the lifetime. After it is chosen
only scalar inequalities remain. The fitted phase uses the section
coordinate, so its slope changes sign on horizontal sections. -/
def AnchorPayment (t : Fin n → UnitSquare) (L δ K C A γ ρ η κ : ℝ) :=
  ∀ {d : TransportDirection} {s a b l r v σ I f : ℝ}
    {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s} {φ : ℝ → ℝ → ℝ},
    a ≤ b → l + 5 ≤ r → v ∈ Icc l r → 0 ≤ f →
    (∀ M x y, |φ M x - φ M y| ≤ |x - y|) →
    let h := F.position v b - F.position v a
    let E := swept F (density t L 200 ∘ d.physical) a b l r
    let Z := sectionTilt t L δ d (F.position v a) (F.position v b) v
    (∃ k : ℂ, ‖k‖ = 1 ∧ (∫ x in Icc (F.position v a) (F.position v b),
      sectionError (tracePhase t L d v) k (-d.sign * σ) x) ≤ I) →
    paymentTests K C A δ γ ρ η κ E Z h σ I f →
    ∃ U : WindowProfile, (1 - 5 * γ) * h ≤ U.M ∧ U.floor = f ∧
      Funded (U.tube F a b l r σ (φ U.M)) U.work ρ η κ ∧
      ∀ u ∈ Icc l r, F.position u b - F.position u a ≤ (1 + γ) * h

theorem anchor_payment :
    ∃ K C A : ℝ, 0 < K ∧ 0 < C ∧ 0 < A ∧
    ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ γ τ ρ η κ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
      0 < γ → γ ≤ 1 / 10 → Accuracy τ ρ η κ →
      AnchorPayment t L δ K C A γ ρ η κ := by
  obtain ⟨K,hk,ctl⟩ := mass_control
  obtain ⟨C,A,hc,ha,move⟩ := moving_window
  refine ⟨K,C,A,hk,hc,ha,?_⟩
  intro n t L δ γ τ ρ η κ c hl opt hp hd pg sg acc d s a b l r v σ I f F φ
    ab time anchor nf contract h E Z initial tests
  obtain ⟨wide,drift,slow,cap,ok⟩ := tests
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.two_le_pi]
  have hv := (flow c hl (ctl hl c) hp hs d).1
  have order := (F.strictMono_position v).monotone ab
  have cost := window_distortion_cost c hl hk.le (ctl hl c) hp hs (rebase F v)
    order (anchor.1.trans anchor.2)
  rw [rebase_swept] at cost
  have size (u) (hu : u ∈ Icc l r) : |F.position u b - F.position u a - h| ≤ γ * h := by
    have shift := window_width (rebase F v) hv order anchor hu
    rw [rebase_position,rebase_position] at shift
    exact shift.trans (cost.trans drift)
  have pos : 0 < h := pos_of_mul_pos_right (by linarith : 0 < γ * h) pg.le
  have large (u) (hu : u ∈ Icc l r) :
      (rebase F v).position u (F.position v a) + 3 ≤ (rebase F v).position u (F.position v b) := by
    rw [rebase_position,rebase_position]
    linarith [(abs_le.mp (size u hu)).1,mul_le_mul_of_nonneg_right sg pos.le]
  have top (u) (hu : u ∈ Icc l r) : F.position u b - F.position u a ≤ (1 + γ) * h := by
    linarith [(abs_le.mp (size u hu)).2]
  have pass := move c hl opt hp hd d (rebase F v) order (by linarith) anchor large
  simp only [rebase_swept,rebase_position] at pass
  let H := I + C * E * (1 + h * (2 * Z + A * E + |σ|))
  have go : Launch F a b l r h γ v σ f H K ρ η κ := by
    refine ⟨ab,time,wide,size,nf,fun u hu =>
      (mul_le_mul_of_nonneg_right (top u hu) (abs_nonneg σ)).trans slow,?_,anchor,ok⟩
    intro u hu
    obtain ⟨k,nk,err⟩ := initial
    obtain ⟨q,nq,bill⟩ := (pass cap).2 u hu nk (-d.sign * σ)
    rw [show |-d.sign * σ| = |σ| by cases d <;> simp [TransportDirection.sign]] at bill
    exact ⟨q,nq,bill.trans (add_le_add err le_rfl)⟩
  obtain ⟨U,mass,floor,paid⟩ := launch c hl hk.le (ctl hl c) hp hs acc pg sg pos go contract
  exact ⟨U,mass,floor,paid,top⟩

end SquarePacking.SquareCovering.Sharp
