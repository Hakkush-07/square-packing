module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PhaseMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unnormalized energy comparison on the actual path pairs

Here C bounds the initial phase, D is the tilt scale in the
weight and t is the small angle threshold. No limit is taken.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {R : ↥f.grid → Work} {μ : ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)


/-- D controls the peak penalty. U controls the cost of a large jump.
The unrestricted test takes U = D. -/
def energyBill (x p C D U t H : ℝ) (size peak jump total joint err : ℝ≥0∞) :=
  ENNReal.ofReal (C / p) * (ENNReal.ofReal (C / D) * peak +
    ((ENNReal.ofReal (U / 8 + t / 2) * jump +
      (ENNReal.ofReal (2*t + 2*H^3) * total + ENNReal.ofReal H * (joint + err))) +
      (ENNReal.ofReal (phaseFee x H / 4) * size + ENNReal.ofReal (4*C*H) * total)))

def pathMass (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (G : Set ℝ) (u : ℝ → ℝ) (y p : ℝ) (right : Bool) (F : ℝ → ℝ → ℝ) :=
  pairMass (spanInterval L y right) G (alongAngle f y id)
    (alongAngle f y (second d u right p)) F

include c in
theorem ComparisonLine.energy (right : Bool) {C D' t : ℝ} (pd : 0 < D') (nt : 0 ≤ t)
    (pm : 0 ≤ μ) (cap : p * ((b / 2 + ε) / x ^ 12) ≤ C)
    (sc : C ≤ 1 / 4) (se : phaseFee x H ≤ 1 / 2)
    (profile : ∀ z ∈ G, ∀ l ∈ spanInterval L y right,
      profileAt f R u y p right z l ≤ peakAt f R μ u y p right z) :
    ENNReal.ofReal p * ENNReal.ofReal (2 * (1 - a) - 5 * σ) ≤
      energyBill x p C D' D' t H (volume G)
        (∫⁻ z in G, ENNReal.ofReal (peakAt f R μ u y p right z))
        (pathMass f G u y p right (jumpPart t)) (pathMass f G u y p right difference)
        (pathMass f G u y p right (jointPart t))
        (∫⁻ z in G, ∫⁻ l in spanInterval L y right, ENNReal.ofReal
          |pathAngle f y (second d u right p z) l - profileAt f R u y p right z l|) := by
  have mx := c.angle_measurable measurable_id
  have my := c.angle_measurable (c.launch right).measurable
  have mm := peak_measurable (R := R) (μ := μ) right c
  have h := phase_total (I := spanInterval L y right) (u := u) (C := C)
    (A := phaseFee x H / 4) (B := 4*C*H) c.paths.measurable mx my mm c.step pd (by
      intro z hz
      obtain ⟨_,hu,hg⟩ := c.line.angles z (c.paths.subset hz)
      have k := (mul_le_mul_of_nonneg_left (hu.trans hg) c.step.le).trans cap
      exact ⟨k,peakAt_nn pm right z,c.phase_rise right hz k sc se⟩)
  have k := secant_total (M := peakAt f R μ u y p right)
    (P := fun z => profileAt f R u y p right z.2 z.1)
    (I := spanInterval L y right) mx my pd nt c.paths.small (by
      intro z hz l hl
      have ht := c.room right hl
      exact ⟨peakAt_nn pm right z,profile z hz l hl,
        c.paths.peak hz (.inr rfl) ht,c.paths.peak hz ((c.launch right).step _ hz) ht⟩)
      measurableSet_uIcc c.paths.measurable
  apply ((mul_le_mul_right c.paths.energy _).trans h).trans
  exact mul_le_mul_right (add_le_add le_rfl (add_le_add k le_rfl)) _

theorem energyBill_mono {x p C D U t H : ℝ} {s s' a a' b b' c c' d d' e e' : ℝ≥0∞}
    (hs : s ≤ s') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    energyBill x p C D U t H s a b c d e ≤ energyBill x p C D U t H s' a' b' c' d' e' := by
  unfold energyBill
  gcongr

end SquarePacking.WastedSpace.SharpWaste.Spans
