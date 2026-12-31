module

public import SquarePacking.SquareCovering.Sharp.AxisLaunch
public import SquarePacking.SquareCovering.Sharp.SixCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Supplying the common budget with the selected short anchors -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ K s r T e N γ U α C A x B f g : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {G : Finset ℤ} {S I : Finset Life} {Y : Batch e N} {σ : ↥I → ℝ}

theorem Selected.short_fit (sel : Selected F S I σ U α e T)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pe : 0 < e) (nt : 0 ≤ T) (pa : 0 < α)
    (schedule : CoverSchedule F r U Y S) (i : ↥I) :
    ShortFit F i.val (σ i) (T * e) (3 * U * ((T + α) * e))
      ((2 + 12 * Real.pi) * α * e * (3 * U) ^ 2) := by
  obtain ⟨z,_,eligible,hit,slope⟩ := sel.anchor i
  have len := (schedule.fit.width (schedule.data.active _ (sel.mem i)) hit.1).2
  obtain ⟨bd,tilt,q,nq,err⟩ := eligible.anchor c hl opt hp hs hit.2 len
  rw [slope]
  refine ⟨bd,z.2,hit.1,tilt.trans (mul_le_mul_of_nonneg_right len (by positivity)),q,nq,?_⟩
  simpa only [TransportDirection.sign,neg_neg,one_mul] using err

/-- Instantiate the launch with the very grid and eligible anchors used
in the two-span test. The long floor scales with the actual swept excess. -/
theorem Selected.launch {Y : Batch (1 / x ^ 24) N}
    (sel : Selected F S I σ (x ^ 8) α (1 / x ^ 24) T)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -4) (stop : L + 5 ≤ r)
    (entry : ∀ᵐ y, fullPhase .vertical (complete t L) (y, s) = entering L .vertical y)
    (grid : RetainedGrid F r x B G) (hx : 110 ≤ x)
    (schedule : CoverSchedule F r (x ^ 8) Y S)
    (nt : 0 ≤ T) (pa : 0 < α) (small : B / (α * 10 ^ 2) ≤ x)
    (pay : AnchorPayment t L δ K C A γ ρ η κ)
    (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ f) (ng : 0 ≤ g)
    (long : ∀ E ∈ Icc (0 : ℝ) (1 / x ^ 11), paymentTests K C A δ γ ρ η κ E 0 (x ^ 8) 0 0 (f * E))
    (short :
      let e := 1 / x ^ 24
      let U := x ^ 8
      ∀ E ∈ Icc 0 (N * (e * U)), ∀ z ∈ Icc 0 (3 * U * ((T + α) * e)),
        ∀ h ∈ Icc (U / 2) (3 * U), ∀ q : ℝ, |q| ≤ T * e →
          paymentTests K C A δ γ ρ η κ E z h q ((2 + 12 * Real.pi) * α * e * (3 * U) ^ 2) g) :
    ∃ (Q : ↥G → WindowProfile) (P : ↥I → WindowProfile),
      (AxisProfiles.mk s r F G I σ Q P).Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ ∧
      (∀ i, (Q i).floor = f * swept F (density t L 200 ∘ TransportDirection.vertical.physical)
        (edge (x ^ 8) i) (edge (x ^ 8) (i.val + 1)) s r) ∧ (∀ i, (P i).floor = g) := by
  have px : 0 < x := by linarith
  exact launch_axis pay hl hp hs start stop entry grid px schedule sel.mem sel.duration
    (fun i j => sel.separate schedule (by linarith) (by linarith) hx pa small
      (grid _ j.property) i) pg sg nf ng
    (sel.short_fit c hl opt hp hs (by positivity) nt pa schedule) long short

end SquarePacking.SquareCovering.Sharp
