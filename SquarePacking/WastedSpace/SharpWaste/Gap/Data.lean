module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Crossing
public import SquarePacking.WastedSpace.SharpWaste.Typical.Additional
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping the matched windows in the equality tests
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint ThreeAngles

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}

/-- Simultaneous good leaves for any choice of sample section in either
direction. The exceptional area is fixed before choosing the section. -/
def Leaves (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (μ d q ε : ℝ) :=
  ∀ j : Bool, ∃ X : Set Point, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ε * x ^ 36) ∧
    ∀ y ∈ Icc 0 L, ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * x ^ 24) ∧
    ∀ u ∈ Icc 0 L, u ∉ U → ∀ z ∈ Icc 0 L ×ˢ Icc 0 L,
      z.1 = move (f j).flow y z.2 u → z ∉ X →
      ∀ v, (axis j).physical z ∈ (P.pinwheelCompletion v).closedTile →
        Agreement f R j (d * (1 / x ^ 6)) (q * (1 / x ^ 6)) μ z
          (P.pinwheelCompletion v).inclination

/-- Global one-sided comparison, including points off the selected
leaves. It is used at the displaced endpoint of a transverse flight. -/
def ExcessCap (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) :=
  ∃ E : Point → ℝ≥0∞, Measurable E ∧ (∫⁻ z, E z) ≤ ENNReal.ofReal (x ^ 21) ∧
    ∀ z : Point, above (rowSignal f R j)
      (magnitude P.pinwheelCompletion δ (axis j)) z.2 z.1 ≤ E z

theorem excess_cap {C F H : ℝ} (nc : 0 ≤ C)
    (hx : 1 ≤ x) (big : 9 * C * ((diskArea 200).toReal * H) ≤ x)
    (hl : 0 ≤ L) (pd : 0 < δ) (small : P.waste ≤ H * x ^ 18)
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
    {j : Bool} (pieces : RowPieces f R j)
    (work : ∃ η κ, ∀ i, ∃ b u, (windows f i).Ready (R i) ρ η κ b u)
    (cmp : ComparisonBounds (f j) (fun i => R ⟨j, .inr i⟩) C F) : ExcessCap f R j := by
  obtain ⟨η,κ,ready⟩ := work
  have me := strip_sum (f j).short (fun i => R ⟨j, .inr i⟩) (ρ := ρ) (η := η) (κ := κ)
    (fun i => ready ⟨j, .inr i⟩) (P.pinwheelCompletion_disjoint hl hl) pd nc
  refine ⟨Spans.rowError f R j C,me.1,?_,row_above pieces cmp⟩
  rw [Spans.rowError,me.2]
  apply ENNReal.ofReal_le_ofReal
  apply cmp.1.trans
  have px : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ (9 * x ^ 2) * C * ((diskArea 200).toReal * (H * x ^ 18)) := by
      have := P.waste_nonneg hl hl
      gcongr
      nlinarith
    _ = 9 * C * ((diskArea 200).toReal * H) * x ^ 20 := by ring
    _ ≤ x * x ^ 20 := mul_le_mul_of_nonneg_right big (by positivity)
    _ = x ^ 21 := by ring

/-- Retain the regularity of the actual working intervals when the
equality tests reindex the selected family. -/
def Prepared {s r M α N k K J A ρ ξ D h γ Z : ℝ}
    (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) :=
  (∃ η κ, ∀ i, ∃ C H, (windows f i).Ready (R i) ρ η κ C H) ∧
  (∀ i, (windows f i).total (R i) ≠ ∞) ∧ (∀ j, RowPieces f R j) ∧ ∀ j, ExcessCap f R j

/-- The matched family in the agreement estimate must be exactly the
one used for the six charges, up to a relabelling of the windows. -/
def SameWindows {ι : Type} (Q : ι → Tube P.pinwheelCompletion δ) (V : ι → Work)
    (flag : ι → Bool) (W μ d q ε : ℝ) :=
  ∃ x s r M α N k K J A ρ ξ D h γ Z : ℝ, 1 ≤ x ∧ L = x ^ 30 ∧ W = x ^ 2 ∧ μ = 1 / x ^ 7 ∧
    ∃ (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
      (R : Index f → Work) (e : Index f ≃ ι),
      (∀ i, Q (e i) = windows f i ∧ V (e i) = R i ∧ flag (e i) = long f i) ∧
      1 / x ^ 2 ≤ δ ∧ δ ≤ slopeCutoffAngle ∧ s ≤ -5 ∧ x ^ 30 + 5 ≤ r ∧
      γ ≤ 1 / 10 ∧ (∀ i, Adjusted (windows f i) (R i)) ∧ Prepared f R ∧ Leaves f R μ d q ε

def shared (q : ℝ) : Typical.Additional :=
  fun Q R flag W μ d ε => SameWindows Q R flag W μ d q ε

abbrev paired (M lo hi H q : ℝ) := Typical.together M lo hi H (shared q)

/-- A smaller phase tolerance is allowed after fixing the slab and
truncation parameters. -/
theorem slack_mono {F N α α' x ξ : ℝ} (h : α ≤ α') :
    comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6) ≤
      comparisonSlack F N α' (x ^ 2) ξ (1 / x ^ 6) := by
  unfold comparisonSlack slopeLoss
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr

/-- The cuts for the high comparison and the subtraction on a long
window can both be used for this choice of threshold q e. -/
theorem cutoffs {q t d lo hi k x α : ℝ} (pq : 0 < q) (sq : 4 * q ≤ lo)
    (st : t ≤ q / 8) (pt : 0 < t) (su : t ≤ 1) (sa : 3 * α ≤ 2 * t)
    (hd : d ∈ Icc lo hi) (large : hi + q ≤ k) (px : 0 < x) (size : 4 / q ≤ x) :
    1 / x ^ 7 ≤ q * (1 / x ^ 6) / 4 ∧
    2 * (q * (1 / x ^ 6)) < d * (1 / x ^ 6) ∧
    3 * α * (1 / x ^ 6) ≤ d * (1 / x ^ 6) - q * (1 / x ^ 6) / 4 ∧
    d * (1 / x ^ 6) + q * (1 / x ^ 6) / 4 ≤ k * (1 / x ^ 6) ∧
    t * (t * (1 / x ^ 6)) ≤ q * (1 / x ^ 6) / 4 := by
  obtain ⟨hl,hh⟩ := hd
  have a := (div_le_iff₀ pq).mp size
  have b := mul_le_of_le_one_right pt.le su
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> linarith

end SquarePacking.WastedSpace.SharpWaste.Gap
