module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PairArea
public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The width law forces transverse drops on each span
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Spans.Joint

variable {n : ℕ} {L s r δ y l u p b D H h a e ζ B τ E : ℝ}
    {P : Packing (Fin n) L L} {j positive : Bool}
    {v q : Point → ℝ} {F : TransverseFlow v s} {G : TransverseFlow q s}
    {w : Point → ℝ≥0∞} {V : ℝ → ℝ → ℝ} {cost : ℝ → ℝ}

def Reliable (P : Packing (Fin n) L L) (j : Bool) (F : TransverseFlow v s)
    (V : ℝ → ℝ → ℝ) (p b y τ z : ℝ) :=
  ∃ W : Set ℝ, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal τ ∧
    ∀ t, t ∉ W → high P (axis j) p (move F y t z,t) = 1 →
      truncate p b (V (move F y t z) t) = 1

set_option maxHeartbeats 600000 in
-- Applying both translated path estimates unfolds two dependent flow budgets.
/-- The signed estimate on one span. The order of the two labels is
chosen by the clock, without a measurable choice of the winding number. -/
theorem signed_span (budget : EntryBudget P.pinwheelCompletion δ (axis j) F r cost)
    (hv : ContDiff ℝ 1 v) (hq : ContDiff ℝ 1 q)
    (hy : y ∈ Icc 0 L) (start : s ≤ -5) (stop : L + 5 ≤ r)
    (ph : 0 < h) (nh : 0 ≤ H) (sh : H ≤ 1 / 2) (sd : D ≤ h)
    (sep : 2 * b < p) (pz : 0 < ζ) (sz : ζ ≤ 1 / 4)
    (period : h * a = ζ) (upper : (1 - cos p) * h ≤ ζ * (1 + ζ)) (small : e ≤ ζ ^ 2)
    (nb : 0 ≤ B) (nt : 0 ≤ τ) (cost' : (p - 2 * b) * τ + 2 * B ≤ 2 * ζ * ((p - 2 * b) * h))
    (mw : Measurable w) (mg : Measurable (reading V p b))
    (fee : NeighborCost G (reading V p b) P j p (2 * D) h w)
    {X : Set ℝ} (mx : MeasurableSet X) (ne : 0 ≤ E) (cx : volume X ≤ ENNReal.ofReal E)
    (get : ∀ z ∈ Icc l u, z ∉ X →
      Safe F cost y h H D z ∧ toll F w y r z ≤ ENNReal.ofReal B ∧
      Reliable P j F V p b y τ z ∧ Ticks P (axis j) F p y z h a e positive)
    (right : Bool) :
    let k := clockShift (axis j) right positive h
    let g := reading V p b
    ENNReal.ofReal ((1 - 4 * ζ) * ((p - 2 * b) * h)) * ENNReal.ofReal (u-l-2*h-3*E) ≤
      ENNReal.ofReal (1 + 4 * H) * ((∫⁻ z, price G g y right (-k) z) +
        ENNReal.ofReal (4 * ζ) * ∫⁻ z, price G g y right k z) := by
  intro k g
  have hk : |k| = h := by
    rcases clock_sign (axis j) right positive h with a|a <;> simp [k,a,abs_of_pos ph]
  have hy' : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨Y,my,size,ok⟩ := paired_labels (l := l) (u := u) ne cx ph.le
  have sub : Y ⊆ Icc l u \ X := fun z hz => ok z hz z (.inr rfl)
  have shift : ∀ z ∈ Y, z+k ∈ Icc l u \ X :=
    fun z hz => ok z hz _ (.inl (by rw [add_sub_cancel_left,hk]))
  apply (mul_le_mul_right size _).trans
  apply pair_area budget hv hy' nh sh (measurableSet_Icc.diff mx)
    (fun z hz => (get z hz.1 hz.2).1) my sub shift (price_measurable hq mg G y right (-k))
    (price_measurable hq mg G y right k)
  intro z hz
  obtain ⟨safe,cz,⟨W,mW,cW,old⟩,ticks⟩ := get z (sub hz).1 (sub hz).2
  obtain ⟨_,cu,⟨T,mT,cT,new⟩,_⟩ := get (z+k) (shift z hz).1 (shift z hz).2
  have spacing := entry_spacing budget hv hy' ph sd safe (u := z+k)
    (by rw [add_sub_cancel_left,hk])
  have forward (t) (ht : t ∈ Icc s r) :
      |move F y t (z+k) - (move F y t z + k)| ≤ 2 * D := by
    simpa only [add_sub_cancel_left,sub_add_eq_sub_sub] using spacing t ht
  have back (t) (ht : t ∈ Icc s r) :
      |move F y t z - (move F y t (z+k) + -k)| ≤ 2 * D := by
    rw [show move F y t z - (move F y t (z+k) + -k) =
      -(move F y t (z+k) - (move F y t z + k)) by ring,abs_neg]
    exact forward t ht
  obtain ⟨i,tick⟩ := ticks right
  rw [period] at tick
  apply tick_price ph (sub_nonneg.mpr (cos_le_one p)) pz sz upper small tick
    (sub_pos.mpr sep) cost'
  · exact path_price sep hy start stop fee ((abs_neg k).trans hk) mw mg hq nb nt cu cz
      mT cT back new right
  rw [neg_sub]
  exact path_price sep hy start stop fee hk mw mg hq nb nt cz cu mW cW forward old right

end SquarePacking.WastedSpace.SharpWaste.Gap
