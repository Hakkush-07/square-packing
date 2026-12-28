module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching the four excursions to the sharp peak cost
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {r a q η d S x p σ ε : ℝ}

theorem four_trips (hu : r < 1) :
    let a := optimizer r
    4 * (2 * (1 - r) / a ^ 2) * √(2 * a) = 2 * a / 3 := by
  let a := optimizer r
  have pa : 0 < a := optimizer_pos hu
  have h : (√a) ^ 5 * √a = 12 * √2 * (1 - r) * √a :=
    congrArg (· * √a) (root_fifth hu)
  rw [← pow_succ,show 5 + 1 = 2 * 3 by decide,pow_mul,sq_sqrt pa.le] at h
  change 4 * (2 * (1 - r) / a ^ 2) * √(2 * a) = 2 * a / 3
  rw [sqrt_mul (by norm_num)]
  field_simp
  linarith only [h]

theorem charge_scale (px : 0 < x) (ps : 0 < S) (pη : 0 < η)
    (eq : 4 * S * √(2 * a) = 2 * a / 3)
    (small : ((4 * S + η) * 3 + 1) * q ≤ η * √(2 * a))
    (sq : σ ≤ q) (cl : |p * x ^ 6 - √(2 * a)| ≤ σ) :
    (2 * a / 3 + σ) * x ^ 18 ≤
      (4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * (q * (1 / x ^ 6))) := by
  have b : √(2 * a) - q ≤ p * x ^ 6 := by linarith [(abs_le.mp cl).1]
  have z : 2 * a / 3 + σ ≤ (4 * S + η) * (p * x ^ 6 - 2 * q) := by
    linarith only [sq,eq,small,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4 * S + η)]
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ x ^ 18)).trans_eq
  field_simp

variable {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L}

/-- The cost is first read in the original indexing of the equality test.
Finiteness of the divided cost is essential when converting from toReal. -/
theorem high_limits {ι : Type} [Fintype ι] {Q : ι → Tube P.pinwheelCompletion δ}
    {R : ι → Work} {flag : ι → Bool} {W μ E b : ℝ} {ν : ι → Measure ℝ}
    (hu : r < 1) (pe : 0 < E) (ps : 0 < σ)
    (cost : six Q R flag W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal b)
    (bal : balanced Q R flag W μ ν r σ d E) (j : TransportDirection) :
    peakCost Q R flag W μ j ≤ ENNReal.ofReal ((2 * optimizer r / 3 + σ) * E) ∧
    returnCost Q R flag ν j ≤ ENNReal.ofReal ((2 * optimizer r / 3 + σ) * E) := by
  rw [six_eq] at cost
  simp only [← ENNReal.div_add_div_same] at cost
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  simp only [ENNReal.add_ne_top] at fin
  obtain ⟨⟨⟨⟨⟨_,_⟩,th⟩,tv⟩,nv⟩,nh⟩ := fin
  obtain ⟨_,_,_,cv,ch,rv,rh⟩ := bal
  have pa := optimizer_pos hu
  have pos : 0 ≤ 2 * optimizer r / 3 + σ := by positivity
  have get {c : ℝ≥0∞} (f : c / ENNReal.ofReal E ≠ ∞)
      (cl : |normalized E c - 2 * optimizer r / 3| < σ) :
      c ≤ ENNReal.ofReal ((2 * optimizer r / 3 + σ) * E) := by
    rw [ENNReal.ofReal_mul pos,← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr pe).ne'
      ENNReal.ofReal_ne_top]
    exact (ENNReal.le_ofReal_iff_toReal_le f pos).mpr (sub_lt_iff_lt_add'.mp (abs_lt.mp cl).2).le
  cases j
  · exact ⟨get tv cv,get nv rv⟩
  exact ⟨get th ch,get nh rh⟩

theorem Leaves.mono {s r M α N k K J A ρ ξ D h γ Z μ : ℝ}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
    (h : Leaves f R μ d q σ) (le : σ ≤ ε) : Leaves f R μ d q ε := by
  intro j
  obtain ⟨X,mx,cx,get⟩ := h j
  refine ⟨X,mx,cx.trans (ENNReal.ofReal_le_ofReal (by gcongr)),?_⟩
  intro y hy
  obtain ⟨U,mu,cu,ok⟩ := get y hy
  exact ⟨U,mu,cu.trans (ENNReal.ofReal_le_ofReal (by gcongr)),ok⟩

theorem reindex_peak {s r M α N k K J A ρ ξ D h γ Z μ : ℝ}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
    {ι : Type} [Fintype ι] {Q : ι → Tube P.pinwheelCompletion δ}
    {V : ι → Work} {flag : ι → Bool} {e : Index f ≃ ι}
    (match' : ∀ i, Q (e i) = windows f i ∧ V (e i) = R i ∧ flag (e i) = long f i)
    (j : Bool) :
    (∫⁻ z, highCharge f R j μ z) ≤ peakCost Q V flag (x ^ 2) μ (across (axis j)) := by
  apply (charge_bound f R j μ).trans_eq
  unfold peakCost along
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  unfold Charging.high
  rw [(match' i).1,(match' i).2.1,(match' i).2.2]

theorem reindex_moving {s r M α N k K J A ρ ξ D h γ Z : ℝ}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
    {ι : Type} [Fintype ι] {Q : ι → Tube P.pinwheelCompletion δ}
    {V : ι → Work} {flag : ι → Bool} {e : Index f ≃ ι}
    (match' : ∀ i, Q (e i) = windows f i ∧ V (e i) = R i ∧ flag (e i) = long f i)
    (ν : ι → Measure ℝ) (d : TransportDirection) :
    movingMeasure (windows f) R (long f) (ν ∘ e) d univ = returnCost Q V flag ν d := by
  rw [(moving_measure ..).1]
  unfold returnCost along
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  unfold moving
  rw [(match' i).1,(match' i).2.1,(match' i).2.2]
  rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
