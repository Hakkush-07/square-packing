module

public import SquarePacking.Finite.Goebel.Bands
public import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One translation for every stack height

Count points of the lattice ℤ - t in each half-open interval. On the unit
interval the shifted floor has one jump, so its integral recovers the
original endpoint. Summing before choosing a shift is essential.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open MeasureTheory Set

/-- The index k represents the strip starting at k - t. Omitting the
left endpoint gives a lower bound even when a stack fits there exactly. -/
def positions (a b t : ℝ) : Finset ℤ := Finset.Ioc ⌊a + t⌋ ⌊b + t⌋

theorem mem_positions {a b t : ℝ} {k : ℤ} :
    k ∈ positions a b t ↔ a < k - t ∧ k - t ≤ b := by
  simp only [positions, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

private def step (x t : ℝ) : ℝ :=
  ⌊x⌋ + (Ico (1 - Int.fract x) 1).indicator (fun _ => (1 : ℝ)) t

private theorem step_eq (x : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    step x t = ⌊x + t⌋ := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  unfold step
  by_cases h : 1 - Int.fract x ≤ t
  · rw [indicator_of_mem (show t ∈ Ico (1 - Int.fract x) 1 from ⟨h, ht.2⟩)]
    unfold Int.fract at h
    have e : ⌊x + t⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [ht.2]
    rw [e]
    push_cast
    rfl
  · rw [indicator_of_notMem (show t ∉ Ico (1 - Int.fract x) 1 from fun ht' => h ht'.1)]
    unfold Int.fract at h
    rw [show ⌊x + t⌋ = ⌊x⌋ from Int.floor_eq_iff.mpr
      ⟨by linarith [ht.1], by linarith⟩, add_zero]

private theorem step_integrable (x : ℝ) : IntegrableOn (step x) (Ico 0 1) := by
  exact (integrableOn_const (by simp : volume (Ico (0 : ℝ) 1) ≠ ⊤)).add
    ((integrableOn_const (by simp)).indicator measurableSet_Ico)

private theorem step_integral (x : ℝ) : ∫ t in Ico 0 1, step x t = x := by
  have sub : Ico (1 - Int.fract x) 1 ⊆ Ico (0 : ℝ) 1 :=
    Ico_subset_Ico_left (by linarith [Int.fract_lt_one x])
  have hi : 1 - Int.fract x ≤ 1 := by linarith [Int.fract_nonneg x]
  have one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico 0 1) := integrableOn_const (by simp)
  unfold step
  rw [integral_add (integrableOn_const (by simp)) (one.indicator measurableSet_Ico),
    setIntegral_const, setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right sub,
    setIntegral_const, Real.volume_real_Ico_of_le hi, Real.volume_real_Ico_of_le zero_le_one]
  simp only [smul_eq_mul, Int.fract]
  ring

/-- One common shift attains at least the sum of interval lengths. -/
theorem average (n : ℕ) (a b : ℕ → ℝ) :
    ∃ t ∈ Ico (0 : ℝ) 1, ∑ i ∈ Finset.range n, (b i - a i) ≤
      ∑ i ∈ Finset.range n, ((positions (a i) (b i) t).card : ℝ) := by
  let f (i : ℕ) (t : ℝ) := step (b i) t - step (a i) t
  have hf (i : ℕ) (_ : i ∈ Finset.range n) : IntegrableOn (f i) (Ico 0 1) :=
    (step_integrable _).sub (step_integrable _)
  have size : volume (Ico (0 : ℝ) 1) = 1 := by simp
  obtain ⟨t, ht, le⟩ := exists_setAverage_le (by simp [size] : volume (Ico (0 : ℝ) 1) ≠ 0)
    (by simp [size]) (integrable_finsetSum _ hf)
  rw [setAverage_eq, Real.volume_real_Ico_of_le zero_le_one, sub_zero, inv_one, one_smul,
    integral_finsetSum _ hf] at le
  have h (i : ℕ) : ∫ t in Ico 0 1, f i t = b i - a i := by
    unfold f
    rw [integral_sub (step_integrable _) (step_integrable _), step_integral, step_integral]
  simp_rw [h] at le
  refine ⟨t, ht, le.trans (Finset.sum_le_sum fun i _ => ?_)⟩
  unfold f positions
  rw [step_eq _ ht, step_eq _ ht, Int.card_Ioc]
  exact_mod_cast Int.self_le_toNat (⌊b i + t⌋ - ⌊a i + t⌋)

/-- The same formula works for the 15-square stacks and the much taller
stacks used for the upright–diamond comparison. -/
theorem band_count (n : ℕ) {W H c s : ℝ} (height : n * c + s = H) :
    ∃ t ∈ Ico (0 : ℝ) 1, n * c * W - n * (1 + s * c - s ^ 2) ≤
      ∑ i ∈ Finset.range n, ((positions ((i + 1 : ℝ) * c * s)
        (c * W + s * H - 1 - (i + 1 : ℝ) * c * s) t).card : ℝ) := by
  let a (i : ℕ) := (i + 1 : ℝ) * c * s
  let b (i : ℕ) := c * W + s * H - 1 - a i
  obtain ⟨t, ht, le⟩ := average n a b
  have total (k : ℕ) : ∑ i ∈ Finset.range k, (b i - a i) =
      k * (c * W + s * H - 1) - k * (k + 1 : ℝ) * c * s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [b, a]
      push_cast
      ring
  rw [total] at le
  refine ⟨t, ht, le_of_eq_of_le ?_ le⟩
  rw [← height]
  ring

end SquarePacking.Goebel.Bands
