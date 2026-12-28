module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.RawError
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Secants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Peak and return tests on the same sample and span
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Charging

/-- The first test pays only the long peak in its leading term.
The second pays only for the jump. -/
def keep {α : Type} [Zero α] (peak : Bool) (z : α) : α := if peak then z else 0

def jumpRate (peak : Bool) (P : ℝ) := if peak then 0 else 4 * P

theorem keep_nonneg {z : ℝ} (peak : Bool) (hz : 0 ≤ z) : 0 ≤ keep peak z := by
  unfold keep
  split <;> first | assumption | exact le_rfl

theorem jumpRate_nn {P : ℝ} (peak : Bool) (p : 0 < P) : 0 ≤ jumpRate peak P := by
  unfold jumpRate
  split <;> positivity

theorem price_point (peak : Bool) {x y P M p t H w : ℝ} (pp : 0 < P)
    (nm : 0 ≤ M) (le : p ≤ M) (nt : 0 ≤ t) (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H)
    (sh : H ≤ 1 / 2) (raw : ∃ θ, (θ ≤ t ∨ θ = P) ∧ θ ≤ P ∧ 2 * |y - θ| ≤ w) :
    ENNReal.ofReal (weight P (keep peak M)) * ENNReal.ofReal (rise x y) ≤
      ENNReal.ofReal (jumpRate peak P / 8 + t / 2) * ENNReal.ofReal (jumpPart t x y) +
      (ENNReal.ofReal (2*t + 2*H^3) * ENNReal.ofReal |y-x| +
        ENNReal.ofReal H * (ENNReal.ofReal (jointPart t x y) +
          (ENNReal.ofReal w + ENNReal.ofReal |y-p|))) := by
  obtain ⟨θ,lo,hi,err⟩ := raw
  obtain ⟨a,b⟩ := two_tests hx hy sh nt pp nm le lo hi
  have nh := hx.1.trans hx.2
  have nj := jumpRate_nn peak pp
  have z : weight P (keep peak M) * rise x y ≤
      (jumpRate peak P / 8 + t / 2) * jumpPart t x y +
      ((2*t + 2*H^3)*|y-x| + H * (jointPart t x y + (2*|y-θ| + max (y-p) 0))) := by
    cases peak
    · simpa [keep,jumpRate,weight,show 4 * P / 8 = P / 2 by ring] using b
    simpa [keep,jumpRate] using a
  rw [← ENNReal.ofReal_mul (weight_range pp (keep_nonneg peak nm)).1,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal z).trans ((ENNReal.ofReal_add_le ..).trans
    (add_le_add le_rfl ((ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl ?_))))
  rw [ENNReal.ofReal_mul nh]
  exact mul_le_mul_right ((ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl
    ((ENNReal.ofReal_add_le ..).trans (add_le_add (ENNReal.ofReal_le_ofReal err)
      (ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))))))) _

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {R : ↥f.grid → Work} {μ : ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

include c in
theorem path_tests (right peak : Bool) {C D' t : ℝ} (pd : 0 < D') (nt : 0 ≤ t)
    (pm : 0 ≤ μ) (cap : p * ((b / 2 + ε) / x ^ 12) ≤ C)
    (sc : C ≤ 1 / 4) (se : phaseFee x H ≤ 1 / 2)
    (profile : ∀ z ∈ G, ∀ l ∈ spanInterval L y right,
      profileAt f R u y p right z l ≤ peakAt f R μ u y p right z)
    {q : Point → ℝ} (mq : Measurable q)
    (raw : ∀ z, ∃ θ, (θ ≤ t ∨ θ = D') ∧ θ ≤ D' ∧
      2 * |magnitude P.pinwheelCompletion δ (across d) z - θ| ≤ q z) :
    ENNReal.ofReal p * ENNReal.ofReal (2 * (1 - a) - 5 * σ) ≤
      energyBill x p C D' (jumpRate peak D') t H (volume G)
        (keep peak (∫⁻ z in G, ENNReal.ofReal (peakAt f R μ u y p right z)))
        (pathMass f G u y p right (jumpPart t)) (pathMass f G u y p right difference)
        (pathMass f G u y p right (jointPart t))
        (ENNReal.ofReal (1 + 4 * H) * (∫⁻ z, ENNReal.ofReal (q z)) +
          ∫⁻ z in G, ∫⁻ l in spanInterval L y right, ENNReal.ofReal
            |pathAngle f y (second d u right p z) l - profileAt f R u y p right z l|) := by
  let v := second d u right p
  let m := peakAt f R μ u y p right
  let Q := fun z => ENNReal.ofReal (q (flight f.flow y v z))
  have mv := (c.launch right).measurable
  have mx := c.angle_measurable measurable_id
  have my := c.angle_measurable mv
  have mm : Measurable (fun z => keep peak (m z)) := by
    cases peak
    · exact measurable_const
    exact peak_measurable right c
  have mq' : Measurable Q := mq.ennreal_ofReal.comp (flight_measurable c.paths.smooth mv)
  have h := phase_total (I := spanInterval L y right) (u := u) (C := C)
    (A := phaseFee x H / 4) (B := 4*C*H) c.paths.measurable mx my mm c.step pd (by
      intro z hz
      obtain ⟨_,hu,hg⟩ := c.line.angles z (c.paths.subset hz)
      have k := (mul_le_mul_of_nonneg_left (hu.trans hg) c.step.le).trans cap
      exact ⟨k,keep_nonneg peak (peakAt_nn pm right z),c.phase_rise right hz k sc se⟩)
  have eq : (∫⁻ z in G, ENNReal.ofReal (keep peak (m z))) =
      keep peak (∫⁻ z in G, ENNReal.ofReal (m z)) := by cases peak <;> simp [keep]
  rw [eq] at h
  let err := fun z : Point => ENNReal.ofReal
    |alongAngle f y v z - profileAt f R u y p right z.2 z.1|
  have k := integrate_rise (M := fun z => keep peak (m z))
    (E := fun z => Q z + err z) (I := spanInterval L y right) mx my
    (fun z hz l hl => by
      have ht := c.room right hl
      have r' := raw (flight f.flow y v (l,z))
      rw [flight_angle] at r'
      exact price_point peak pd (peakAt_nn pm right z) (profile z hz l hl) nt
        (c.paths.peak hz (.inr rfl) ht) (c.paths.peak hz ((c.launch right).step _ hz) ht)
        c.paths.small r') measurableSet_uIcc c.paths.measurable
  rw [iterated_add mq',iterated_eq mq'] at k
  have fee := c.paths.area (c.launch right) c.sample c.peak measurableSet_uIcc
    (c.room right) mq.ennreal_ofReal
  apply (((mul_le_mul_right c.paths.energy _).trans h).trans
    (mul_le_mul_right (add_le_add le_rfl (add_le_add k le_rfl)) _)).trans
  exact energyBill_mono le_rfl le_rfl le_rfl le_rfl le_rfl (add_le_add fee le_rfl)

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
