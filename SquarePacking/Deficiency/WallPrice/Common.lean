module

public import SquarePacking.Deficiency.WallPrice.Budgets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One packing subsequence for every cutoff and wall

Take limits in a countable product of extended half-lines. The
area estimate rules out infinite coordinates in the selected budgets. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter
open scoped Topology

/-- L and B are the low and middle costs, independent of the cutoff.
The argument only needs the area estimate eventually at each fixed j. -/
theorem common_limits (L B : ℕ → Fin 4 → ℝ≥0∞) (H : ℕ → ℕ → Fin 4 → ℝ≥0∞)
    (area : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∑ s, (2 * L n s + 2 * B n s + H j n s) ≤ ENNReal.ofReal (4 + ε)) :
    ∃ (pick : ℕ → ℕ) (l b : Fin 4 → ℝ≥0∞) (h : ℕ → Fin 4 → ℝ≥0∞),
      StrictMono pick ∧
      (∀ s, Tendsto (fun n => L (pick n) s) atTop (𝓝 (l s))) ∧
      (∀ s, Tendsto (fun n => B (pick n) s) atTop (𝓝 (b s))) ∧
      (∀ j s, Tendsto (fun n => H j (pick n) s) atTop (𝓝 (h j s))) ∧
      (∀ j, ∑ s, (2 * l s + 2 * b s + h j s) ≤ 4) ∧
      ∑ s, (2 * l s + 2 * b s + liminf (fun j => h j s) atTop) ≤ 4 := by
  obtain ⟨⟨l, b, h⟩, pick, mono, lim⟩ :=
    CompactSpace.tendsto_subseq (fun n => (L n, B n, fun j => H j n))
  have fl := lim.fst_nhds
  have fm := lim.snd_nhds.fst_nhds
  have fh := lim.snd_nhds.snd_nhds
  have low (s) : Tendsto (fun n => L (pick n) s) atTop (𝓝 (l s)) :=
    tendsto_pi_nhds.mp fl s
  have mid (s) : Tendsto (fun n => B (pick n) s) atTop (𝓝 (b s)) :=
    tendsto_pi_nhds.mp fm s
  have high (j s) : Tendsto (fun n => H j (pick n) s) atTop (𝓝 (h j s)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp fh j) s
  have bound (j) : ∑ s, (2 * l s + 2 * b s + h j s) ≤ 4 := by
    have cost := tendsto_finsetSum Finset.univ fun s _ =>
      (((low s).add (low s)).add ((mid s).add (mid s))).add (high j s)
    simp only [← two_mul] at cost
    have approach : Tendsto (fun i : ℕ => ENNReal.ofReal (4 + 1 / ((i : ℝ) + 1)))
        atTop (𝓝 4) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 4)
    apply ge_of_tendsto approach
    exact Eventually.of_forall fun i =>
      le_of_tendsto cost (mono.tendsto_atTop.eventually (area j _ (by positivity)))
  exact ⟨pick, l, b, h, mono, low, mid, high, bound,
    four_walls (fun s => 2 * l s + 2 * b s) h bound⟩

/-- At each fixed cutoff the limiting high cost of any one wall is at
most four. The slack to five gives the eventual bound used in sampling. -/
theorem high_eventually_le {l b h : Fin 4 → ℝ≥0∞}
    (costs : ∑ s, (2 * l s + 2 * b s + h s) ≤ 4)
    {s : Fin 4} {H : ℕ → ℝ≥0∞} (high : Tendsto H atTop (𝓝 (h s))) :
    ∀ᶠ n in atTop, H n ≤ 5 := by
  have step : 2 * l s + 2 * b s + h s ≤ 4 :=
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s)).trans costs
  have bound : h s < 5 := (le_add_self.trans step).trans_lt (by norm_num)
  exact high.eventually (ge_mem_nhds bound)

theorem real_budget {l b h : Fin 4 → ℝ≥0∞}
    (bound : ∑ s, (2 * l s + 2 * b s + h s) ≤ 4) :
    (∀ s, l s ≠ ∞ ∧ b s ≠ ∞ ∧ h s ≠ ∞) ∧
    ∑ s, (2 * (l s).toReal + 2 * (b s).toReal + (h s).toReal) ≤ 4 := by
  have fin (s) : 2 * l s + 2 * b s + h s ≠ ∞ := by
    apply ne_of_lt
    exact lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ s)).trans bound) (by norm_num)
  have each (s) := fin s
  simp only [two_mul, ENNReal.add_ne_top, and_self] at each
  refine ⟨fun s => ⟨(each s).1.1, (each s).1.2, (each s).2⟩, ?_⟩
  have real := ENNReal.toReal_mono (by norm_num) bound
  rw [ENNReal.toReal_sum (fun s _ => fin s)] at real
  rw [ENNReal.toReal_ofNat] at real
  apply le_trans _ real
  apply Finset.sum_le_sum
  intro s _
  have pair := ENNReal.add_ne_top.mp (fin s)
  have ab := ENNReal.add_ne_top.mp pair.1
  rw [ENNReal.toReal_add pair.1 pair.2,
    ENNReal.toReal_add ab.1 ab.2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]

end SquarePacking.Deficiency.WallPrice
