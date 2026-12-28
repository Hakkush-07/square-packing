module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common energy threshold on the two axes

A transport cutoff x⁻⁹ works throughout the interval of admissible
smoothing caps. Its exceptional width is of order at most x²⁷.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

/-- The actual fractional part can move in a left neighborhood of a.
The lower bound uses the energy threshold at the right endpoint. -/
def Offset (k : ℕ) (L a : ℝ) : Prop :=
  ∃ r ∈ Icc (a / 2) a, L = (k : ℝ) + r

theorem Offset.fixed {a L : ℝ} {k : ℕ} (ha : 0 < a) (eq : L = (k : ℝ) + a) :
    Offset k L a := ⟨a,⟨by linarith,le_rfl⟩,eq⟩

theorem energy_sections {a M q σ : ℝ} (ha : 0 < a) (hu : a < 1)
    (pm : 0 < M) (pq : 0 < q) (ps : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n k : ℕ} {δ : ℝ}, Offset k (x ^ 30) a →
      ∀ P : Packing (Fin n) (x ^ 30) (x ^ 30), P.waste ≤ M * x ^ 18 →
      1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * x ^ 30) ∧
      ∀ y ∈ Icc 0 (x ^ 30), y ∉ X →
        ENNReal.ofReal (2 * (1 - a) - σ) ≤
          lineEnergy d (signedField P.pinwheelCompletion δ) y := by
  obtain ⟨C,η,pc,pt,energy⟩ := exists_signed_lineEnergy_bound
  let ε := min (min (a / 2) (1 - a)) (σ / 4)
  have pe : 0 < ε := lt_min (lt_min (half_pos ha) (sub_pos.mpr hu)) (by positivity)
  have ra : ε ≤ a / 2 := (min_le_left ..).trans (min_le_left ..)
  have rb : ε ≤ 1 - a := (min_le_left ..).trans (min_le_right ..)
  have rs : ε ≤ σ / 4 := min_le_right ..
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 9 ≠ 0)).eventually (eventually_ge_atTop (1 / η)),
    (tendsto_pow_atTop (by decide : 18 ≠ 0)).eventually (eventually_ge_atTop (2 / σ)),
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually
      (eventually_ge_atTop (C * (M + M ^ 2) / (q * ε)))] with x one size gap width
  intro n k δ side P low lo hs d
  have px := zero_lt_one.trans_le one
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have ht : 1 / x ^ 9 ≤ η := (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ pt).mp size)
  have hδ : 1 / x ^ 9 ≤ δ ^ 2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) lo 2)
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by decide))
  obtain ⟨r,⟨lr,ur⟩,eq⟩ := side
  have e := @energy k n r (1 / x ^ 9) δ ε (by positivity) ht hp hs hδ pe (ra.trans lr)
    (rb.trans (by linarith only [ur]))
  rw [← eq] at e
  have h := e P d
  refine ⟨_,h.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have nw := P.waste_nonneg (by positivity) (by positivity)
    calc
      _ ≤ C * (M * x ^ 18 / (1 / x ^ 9) + 1 / x ^ 9 * (M * x ^ 18) ^ 2) / ε := by
        gcongr
      _ = C * (M + M ^ 2) * x ^ 27 / ε := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ pe]
        linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos pq pe)).mp width)
          (show 0 ≤ x ^ 27 by positivity)]
  intro y hy out
  have g : (1 / x ^ 9) ^ 2 ≤ σ / 2 := by
    rw [div_pow,one_pow,← pow_mul]
    field_simp
    exact (div_le_iff₀ ps).mp gap
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_of_not_ge (fun c => out ⟨hy,c⟩))
  linarith only [ur,rs,g,mul_nonneg (sq_nonneg (1 / x ^ 9))
    (add_nonneg ((half_pos ha).le.trans lr) pe.le)]

end SquarePacking.WastedSpace.SharpWaste.Spans
