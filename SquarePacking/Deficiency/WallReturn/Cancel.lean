module

public import SquarePacking.Deficiency.WallReturn.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation on nested height intervals

At every step compare the mass after translation to the mass
on the next interval. The intermediate terms cancel. The proof
works in nonnegative integrals and avoids choosing a smooth cutoff. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallReturn

open WastedSpace.SharpWaste

def up (f g : Point → ℝ) (z : Point) := ENNReal.ofReal (max (g z - f z) 0)
def change (f g : Point → ℝ) (z : Point) := ENNReal.ofReal |g z - f z|
def mass (f : Point → ℝ) (S : Set Point) := ∫⁻ z in S, ENNReal.ofReal (f z)

variable {f g : Point → ℝ} {S : Set Point}

theorem split (mf : Measurable f) (mg : Measurable g)
    (nf : ∀ z, 0 ≤ f z) (ng : ∀ z, 0 ≤ g z) (S : Set Point) :
    2 * (∫⁻ z in S, up f g z) + mass f S =
      (∫⁻ z in S, change f g z) + mass g S := by
  have mu : Measurable (up f g) := ((mg.sub mf).max measurable_const).ennreal_ofReal
  have mc : Measurable (change f g) := (continuous_abs.measurable.comp (mg.sub mf)).ennreal_ofReal
  unfold mass
  rw [← lintegral_const_mul _ mu, ← lintegral_add_right _ mf.ennreal_ofReal,
    ← lintegral_add_left mc]
  apply lintegral_congr
  intro z
  change 2 * ENNReal.ofReal (max (g z - f z) 0) + ENNReal.ofReal (f z) =
    ENNReal.ofReal |g z - f z| + ENNReal.ofReal (g z)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (nf z),
    ← ENNReal.ofReal_add (abs_nonneg _) (ng z)]
  congr 1
  rcases le_total (f z) (g z) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

private theorem telescope {P : ℕ → ℝ≥0∞} {b q : ℝ≥0∞}
    (fin : ∀ i, P i ≠ ∞) (n : ℕ)
    (step : ∀ i < n, b + P i ≤ q + P (i + 1)) :
    (n : ℝ≥0∞) * b ≤ n * q + P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i h => step i (Nat.lt_succ_of_lt h))
    have next := step n (Nat.lt_succ_self _)
    apply (ENNReal.add_le_add_iff_right (fin n)).mp
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    calc
      _ = n * b + (b + P n) := by ac_rfl
      _ ≤ n * q + P n + (q + P (n+1)) := add_le_add prev next
      _ = _ := by ac_rfl

/-- Both signs use the same total variation. For the decreasing
part use the inverse transfer before cancelling the intermediate mass. -/
theorem cancel (mf : Measurable f) (mg : Measurable g)
    (nf : ∀ z, 0 ≤ f z) (ng : ∀ z, 0 ≤ g z)
    (fin : (∫⁻ z, ENNReal.ofReal (f z)) ≠ ∞)
    {B : ℕ → Set Point} (mono : Monotone B) {n : ℕ} {err : ℝ≥0∞}
    (go : ∀ i < n, mass g (B i) ≤ mass f (B (i + 1)) + err)
    (back : ∀ i < n, mass f (B i) ≤ mass g (B (i + 1)) + err) :
    let total := (n : ℝ≥0∞) * ((∫⁻ z in B n, change f g z) + err) +
      ∫⁻ z, ENNReal.ofReal (f z)
    (n : ℝ≥0∞) * (2 * ∫⁻ z in B 0, up f g z) ≤ total ∧
    (n : ℝ≥0∞) * (2 * ∫⁻ z in B 0, up g f z) ≤ total := by
  intro total
  have finite (i) : mass f (B i) ≠ ∞ :=
    ne_top_of_le_ne_top fin (setLIntegral_le_lintegral _ _)
  have fee : mass f (B n) ≤ ∫⁻ z, ENNReal.ofReal (f z) :=
    setLIntegral_le_lintegral _ _
  constructor
  · apply le_trans _ (add_le_add le_rfl fee)
    apply telescope finite
    intro i hi
    apply le_trans (add_le_add (mul_le_mul_right (lintegral_mono_set
      (f := up f g) (mono (Nat.zero_le i))) _) le_rfl)
    rw [split mf mg nf ng]
    exact (add_le_add (lintegral_mono_set (mono hi.le)) (go i hi)).trans_eq (by ac_rfl)
  apply le_trans _ (add_le_add le_rfl fee)
  apply telescope finite
  intro i hi
  apply le_trans (add_le_add (mul_le_mul_right (lintegral_mono_set
    (f := up g f) (mono (Nat.zero_le (i + 1)))) _) (back i hi))
  rw [← add_assoc,split mg mf ng nf, show change g f = change f g from by
    funext z; rw [change,change,abs_sub_comm]]
  exact (add_le_add (add_le_add (lintegral_mono_set (mono hi)) le_rfl)
    le_rfl).trans_eq (by ac_rfl)

end SquarePacking.Deficiency.WallReturn
