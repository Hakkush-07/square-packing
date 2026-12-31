module

public import SquarePacking.SquareCovering.Sharp.LocalJunction
public import SquarePacking.WastedSpace.SharpWaste.Charging.Persistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuing a split across the section with a summable error -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {f : ℕ → ι} {n : ℕ} {a r t p ρ σ A u z : ℝ}
    {H : ℝ → ℝ} {i j : ι}

structure CoverPaid (X Y θ : ι → ℝ) (a r t ρ A : ℝ) (H : ℝ → ℝ) : Prop where
  cost : SectionFee H a r ρ A
  patches : ∀ i, X i ∈ Icc a r → |Y i - t| ≤ 1 → ∃ G,
    CoverPatch (fun k => X k - X i) (fun k => Y k - Y i) G (fee H ρ (X i)) ρ ∧
      G i ∧ ∀ j, |X j - X i| ≤ 2 → |Y j - Y i| ≤ 2 → G j
  nearby : ∀ i, X i ∈ Icc a r → |Y i - t| ≤ 1 → ∀ j, |X j - X i| ≤ 2 →
    |Y j - Y i| ≤ 2 → θ j ≤ fee H ρ (X i)
  angle : ∀ i, X i ∈ Icc a r → |Y i - t| ≤ 1 → θ i ≤ fee H ρ (X i)

namespace CoverPaid

theorem strip (D : CoverPaid X Y θ a r t ρ A H) :
    Strip X Y a r t ρ (52 * A / ρ ^ 2) (spent H a ρ A) := by
  refine ⟨D.cost.pos, D.cost.narrow, D.cost.spent_max, fun _ hx => D.cost.spent_le hx, ?_⟩
  intro i j p σ hx S
  have hr : X i ∈ Icc a r := ⟨hx.1, hx.2.le⟩
  have lim := (D.cost.spent_le (x := X i) ⟨hx.1, by linarith [hx.2]⟩).trans D.cost.spent_max
  obtain ⟨dx, dy, left, right⟩ := S.safe D.cost.narrow lim
  obtain ⟨G, P, hi, near⟩ := D.patches i hr left
  have hj := near j (abs_le.mpr (by constructor <;> linarith [D.cost.pos, dx.1, dx.2]))
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp left, abs_le.mp right]))
  obtain ⟨k, step⟩ := P.advance hi hj S.sign dx dy
  exact ⟨k, step.trans (D.cost.pay hx.1 (by linarith [dx.1]))⟩

theorem run (D : CoverPaid X Y θ a r t ρ A H)
    (R : Rows X Y f n a r t p ρ σ (spent H a ρ A)) :
    Run X Y θ f n r t p ρ σ (rowError A ρ) := by
  let c := fun m => spent H a ρ A (X (f m))
  have bound (m) (hm : m ≤ n) : c m ≤ rowError A ρ := D.cost.spent_le (R.core m hm)
  have init : 0 ≤ c 0 := (abs_nonneg _).trans (R.state 0 (Nat.zero_le n)).first
  have total : c n - c 0 ≤ rowError A ρ := (sub_le_self _ init).trans (bound n le_rfl)
  refine ⟨D.cost.pos, D.cost.narrow, D.cost.spent_max, R.endPoint, ?_, R.total.trans total, ?_⟩
  · intro m hm
    have S := R.state m hm
    have le := bound m hm
    exact ⟨S.sign, S.spacing, S.offset.trans le, S.first.trans le, S.second.trans le⟩
  apply le_trans _ total
  rw [← Finset.sum_range_sub c n]
  apply Finset.sum_le_sum
  intro m hm
  have lt := Finset.mem_range.mp hm
  have left := (R.core m lt.le).1
  have safe := (R.state m lt.le).safe D.cost.narrow ((bound m lt.le).trans D.cost.spent_max)
  have pr := D.cost.pos
  have angle := D.angle (f m) ⟨left, (R.before m lt).le⟩ safe.2.2.1
  have nn : 0 ≤ fee H ρ (X (f m)) := fee_dominates D.cost.cont pr (fun _ _ => D.cost.nn _)
  apply angle.trans
  apply le_trans _ (D.cost.pay (y := X (f (m + 1))) left (by linarith [safe.1.1]))
  rw [le_div_iff₀ pr, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [D.cost.narrow]) nn

theorem start (D : CoverPaid X Y θ a r ((Y i + Y j) / 2) ρ A H)
    (start : X i ∈ Icc a r) (sign : |σ| = 1)
    (off : X j - X i ∈ Icc ρ (1 - ρ))
    (height : σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4)) :
    ∃ n f, f 0 = i ∧ f 1 = j ∧
      Run X Y θ f n r ((Y i + Y j) / 2) (X j - X i) ρ σ (rowError A ρ) := by
  have pr := D.cost.pos
  have sr := D.cost.narrow
  have x : |X j - X i| ≤ 1 - ρ := abs_le.mpr ⟨by linarith [off.1, off.2], off.2⟩
  have y : |Y j - Y i| ≤ 5 / 4 := by
    have eq := abs_of_pos (show 0 < σ * (Y j - Y i) by linarith [height.1])
    rw [abs_mul, sign, one_mul] at eq
    exact eq.trans_le height.2
  obtain ⟨G, P, hi, near⟩ := D.patches i start
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp y]))
  have hj := near j (by linarith) (by linarith)
  have h := (P.signed sign).pitch hi hj (by simp) (by linarith)
    (by simp) (by rw [abs_mul,sign]; linarith)
    (by rw [sub_self, sub_zero]; linarith)
    (by simpa using (show 0 < σ * (Y j - Y i) by linarith [height.1]))
    (by simpa using (show σ * (Y j - Y i) ≤ 3 / 2 by linarith [height.2]))
  have sq : σ ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
  simp only [sub_self, mul_zero, sub_zero] at h
  rw [show σ * (Y j - Y i) - 1 = σ * (Y j - Y i - σ) by linarith only [sq],
    abs_mul, sign, one_mul] at h
  have nn : 0 ≤ ∫ u in Icc a (X i), H u := integral_nonneg D.cost.nn
  have v : |Y j - Y i - σ| ≤ 2 * spent H a ρ A (X i) := by
    apply h.trans
    apply le_trans (b := 4 * fee H ρ (X i) / ρ)
    · rw [le_div_iff₀ pr]
      nlinarith [fee_dominates D.cost.cont pr (x := X i) (fun _ _ => D.cost.nn _)]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (D.cost.fee_le start) (by norm_num : (0:ℝ) ≤ 4)) pr.le)
    unfold spent
    rw [show 4 * (A / (ρ / 2)) / ρ = 2 * (4 * A / ρ ^ 2) by ring]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m,g,hi,hj,rows⟩ := D.strip.continue_rows ⟨start.1, by linarith [start.2]⟩
    (initial_state sign off v (by linarith [abs_nonneg (Y j - Y i - σ)]))
  exact ⟨m,g,hi,hj,D.run rows⟩

theorem persist (S : Seed X Y i j u z t ρ σ) {A : ℝ} {H G : ℝ → ℝ}
    (right : CoverPaid X Y θ u z t ρ A H)
    (left : CoverPaid (fun k => -X k) Y θ (-z) (-u) t ρ A G) :
    Persistence X Y θ i j u z t ρ σ (rowError A ρ) := by
  have mid : (Y j + Y i) / 2 = t := by rw [add_comm]; exact S.midpoint
  have lt : X i < X j := by linarith [S.off.1, right.cost.pos]
  have first : X i ∈ Icc u z := ⟨S.first, lt.le.trans S.last⟩
  have last : -X j ∈ Icc (-z) (-u) := ⟨by linarith [S.last], by linarith [S.first]⟩
  constructor
  · rw [← S.midpoint] at right ⊢
    exact right.start first S.sign S.off S.height
  rw [← mid] at left ⊢
  have off : -X i - -X j ∈ Icc ρ (1 - ρ) := by rw [neg_sub_neg]; exact S.off
  have height : -σ * (Y i - Y j) ∈ Icc (3 / 4) (5 / 4) := by
    rw [neg_mul, ← mul_neg, neg_sub]; exact S.height
  simpa only [neg_sub_neg] using left.start (i := j) (j := i) last
    ((abs_neg _).trans S.sign) off height

end CoverPaid

end SquarePacking.SquareCovering.Sharp
