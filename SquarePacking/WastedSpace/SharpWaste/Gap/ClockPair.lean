module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed comparison of the actual widths modulo one
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {w : Point → ℝ≥0∞} {cost : ℝ → ℝ}

def clockShift (d : TransportDirection) (right positive : Bool) (h : ℝ) :=
  directed positive (stepSize (across d) right h)

theorem clock_opposite (d : TransportDirection) (positive : Bool) (h : ℝ) :
    clockShift d false positive h = -clockShift d true positive h := by
  cases d <;> cases positive <;> simp [clockShift,directed,stepSize,across,orient]

theorem clock_sign (d : TransportDirection) (right positive : Bool) (h : ℝ) :
    clockShift d right positive h = h ∨ clockShift d right positive h = -h := by
  cases d <;> cases positive <;> cases right <;>
    simp [clockShift,directed,stepSize,across,orient]

private theorem sign_error (d : TransportDirection) (right positive : Bool)
    {h a u e : ℝ} (nh : 0 ≤ h) (close : |u - directed positive a| ≤ e) :
    |-(orient (across d) (clockShift d right positive h)) * u - directed right (h * a)| ≤
      h * e := by
  have eq : |h * (u - directed positive a)| ≤ h * e := by
    rw [abs_mul,abs_of_nonneg nh]
    exact mul_le_mul_of_nonneg_left close nh
  rw [abs_le] at eq ⊢
  cases d <;> cases right <;> cases positive <;>
    simp only [clockShift,stepSize,directed,Bool.false_eq_true,ite_true,ite_false,across,orient]
      at * <;> constructor <;> linarith only [eq.1,eq.2]

private theorem remove_sign (right : Bool) {g D p u e H : ℝ}
    (h : 4 * integerDistance (g - p) ≤ 4 * H + 2 * H)
    (b : |g - directed right D| ≤ 2 * H) (c : |p - directed right u| ≤ e) (nh : 0 ≤ H) :
    ∃ n : ℤ, |D - (u + n)| ≤ 4 * H + e := by
  let k := round (g - p)
  have v : |g - p - k| ≤ 2 * H := by unfold integerDistance at h; unfold k; linarith
  cases right
  · refine ⟨-k,?_⟩
    rw [Int.cast_neg]
    simp only [directed,Bool.false_eq_true,ite_false,abs_le] at b c v ⊢
    constructor <;> linarith
  refine ⟨k,?_⟩
  simp only [directed,ite_true,abs_le] at b c v ⊢
  constructor <;> linarith

/-- No sign masks, peak bounds or retained grid cells are needed to
compare with the common exterior value on a good path. -/
private theorem outer_gain
    (budget : EntryBudget P.pinwheelCompletion δ d F r cost) (low : H ≤ δ / 2)
    (hy : y ∈ Icc s r) (right : Bool) (hr : remote L right ∈ Icc s r)
    {z : ℝ} (safe : Safe F cost y p H B z) (hl : 0 ≤ L)
    (inside : move F y (remote L right) z ∈ Icc 0 L) :
    ‖phaseSection P.pinwheelCompletion d y z -
      (if right then gridPhase L else 1) * gridPhase (phaseGain F y (remote L right) z)‖ ≤
      2 * H := by
  let l := F.label (z,y)
  have old := budget.low l (safe.1.trans low)
  have a := (old y hy).2.2.2
  have b := (old _ hr).2.2.2
  have eq : phaseSection P.pinwheelCompletion d (remote L right)
      (F.position (remote L right) l) = if right then gridPhase L else 1 := by
    cases right
    · exact left_phase P hl d inside
    exact right_phase P hl d inside
  unfold pathResidual at a b
  rw [show F.position y l = z from F.position_label (z,y)] at a
  rw [eq] at b
  let v := sourceIntegral F y (windowSource P.pinwheelCompletion δ d) l
  rw [← mul_one ‖_ - _‖,← norm_gridPhase v,← norm_mul,sub_mul,mul_assoc,
    ← gridPhase_add,phaseGain,show _ - v + v = _ from sub_add_cancel _ v]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phaseSection P.pinwheelCompletion d s l) _).trans
    (by rw [norm_sub_rev (phaseSection P.pinwheelCompletion d s l)]; linarith [safe.1])

/-- A fixed sign on the principal tiles gives opposite time directions
on the two spans. Both widths are measured on the original tiles. -/
theorem clock_pair (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (budget : EntryBudget P.pinwheelCompletion δ d F r cost)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (low : H ≤ δ / 2) (nh : 0 ≤ H) (pp : 0 < p) (sm : B ≤ p)
    (mw : Measurable w) (ctrl : WidthCost P δ γ d p w)
    (right positive : Bool) (i : spanInterval L y right ⊆ Icc s r)
    {z h a e : ℝ} (step : h ∈ Icc 0 p)
    (fit : |traceLine P.pinwheelCompletion δ (across d) y z - directed positive a| ≤ e)
    (diff : crossError P.pinwheelCompletion δ (across d) y z
      (clockShift d right positive h) ≤ 2 * H)
    (ok : ∀ u ∈ ({z,z + clockShift d right positive h} : Set ℝ),
      Safe F cost y p H B u ∧ toll F w y r u ≤ ENNReal.ofReal H ∧
        move F y (remote L right) u ∈ Icc 0 L) :
    let D := spanWidth P d F γ y right
    ∃ n : ℤ, |(1 - cos γ) * (D (z + clockShift d right positive h) - D z) -
      (h * a + n)| ≤ 4 * H + h * e := by
  intro D
  let v := z + clockShift d right positive h
  have near : |v - z| ≤ p := by
    rw [show v - z = clockShift d right positive h by unfold v; ring]
    rcases clock_sign d right positive h with a|a <;> rw [a] <;>
      simpa [abs_of_nonneg step.1] using step.2
  have q := i (left_mem_uIcc : y ∈ uIcc y (remote L right))
  have r' := i (right_mem_uIcc : remote L right ∈ uIcc y (remote L right))
  obtain ⟨sz,tz,iz⟩ := ok z (.inl rfl)
  obtain ⟨sv,tv,iv⟩ := ok v (.inr rfl)
  have b := compare_widths hp hs hy right i mw ctrl nh tv tz (fun u hu => by
    have e' := entry_spacing budget hv q pp sm sz near u hu
    linarith only [sm,near,e',abs_sub_abs_le_abs_sub (move F y u v - move F y u z) (v-z)])
  have left := outer_gain budget low q right r' sz (hy.1.trans hy.2) iz
  have right' := outer_gain budget low q right r' sv (hy.1.trans hy.2) iv
  rw [crossError,phase_section_cross,phase_section_cross,across_twice] at diff
  exact remove_sign right (phase_pair (by split <;> simp) left right' diff) b
    (sign_error d right positive step.1 fit) nh

end SquarePacking.WastedSpace.SharpWaste.Gap
