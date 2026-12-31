module

public import SquarePacking.SquareCovering.Sharp.LongLabels
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform widths of discarded long windows in labels and physical sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

/-- Set e = x⁻²⁴. Relative to the width E/e, the first error saves one
power of x and the large-window discard saves five. The boundary term
only uses the radius of the flatness test. -/
def longLoss (x E : ℝ) :=
  8 * (transportFactor * E) * x ^ 23 + 2 * x ^ 8 * (longWeight * E) / (1 / x ^ 11) +
    2 * x ^ 26

theorem long_selection :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      5 ≤ x → 0 < δ → δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      ∀ d : TransportDirection, ∀ᵐ s : ℝ, s ≤ -(x ^ 25 + 11) → ∀ r ≥ L + (x ^ 25 + 11),
      ∀ F : TransverseFlow (d.sectionVelocity (speed t L δ)) s,
      let E := (n : ℝ) - L ^ 2
      ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (longLoss x E) ∧
        (∀ y ∈ Icc 0 L, y ∉ V → ∀ a b, y ∈ Icc a b → b - a = x ^ 8 →
          LongWindow t L δ x C d F r a b) ∧
        ∀ u ∈ Icc s r, ∃ Y : Set ℝ, MeasurableSet Y ∧
          volume Y ≤ ENNReal.ofReal (longLoss x E + 3 * transportFactor * E) ∧
          ∀ z ∈ Icc 0 L, z ∉ Y → F.label (z, u) ∈ Icc 0 L \ V := by
  obtain ⟨C, pc, paths⟩ := good_paths
  refine ⟨C, pc, ?_⟩
  intro n t L x δ c hl opt hx hp hd small d
  have ox : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have p := transportFactor_pos
  have q := longWeight_pos
  have hs' : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  obtain ⟨K, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs' d).1
  filter_upwards [paths c hl opt hx hp hd small d] with s path
  intro hs r hr F E
  have ne : 0 ≤ E := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have bx : 0 < x ^ 25 := by positivity
  have sr : s ≤ r := by linarith
  obtain ⟨D, U, budget, cost, mu, su, _, good⟩ := path (by linarith) r sr F
  obtain ⟨B, mb, sb, low⟩ := budget.long_labels cv c hl sr cost
    (by positivity : 0 < x ^ 8) (by positivity : 0 < 1 / x ^ 11)
  let V := (U ∪ B) ∪ margins L (x ^ 26)
  have mv : MeasurableSet V :=
    (mu.union mb).union (measurableSet_Icc.union measurableSet_Icc)
  have size : volume V ≤ ENNReal.ofReal (longLoss x E) := by
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add su sb))
      (margins_size _ (by positivity : 0 ≤ x ^ 26))).trans_eq
    unfold longLoss E
    unfold E at ne
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨V, mv, size, ?_, ?_⟩
  · intro y hy off a b hit len
    have margin := inside_margins (S := x ^ 26) (A := 0) (x := y) hy
      (by rw [add_zero]; exact fun h => off (Or.inr h)) (by simp)
    obtain ⟨mass, width⟩ := low y (fun h => off (Or.inl (Or.inr h))) a b hit len.le
    have le := power_mono ox (by decide : 8 ≤ 26)
    refine ⟨len, (Icc_subset_Icc (by linarith [hit.2]) (by linarith [hit.1])).trans margin,
      mass, width, y, hit, ?_⟩
    intro u hu
    exact (good y (fun h => off (Or.inl (Or.inl h)))).2.2.2 margin u
      (Icc_subset_Icc (by linarith [hu.1]) (by linarith [hu.2]))
  intro u hu
  let A := transportFactor * E
  have na : 0 ≤ A := mul_nonneg p.le ne
  have nn : 0 ≤ longLoss x E := by unfold longLoss; positivity
  let Y := F.position u '' V ∪ margins L A
  refine ⟨toMeasurable volume Y, measurableSet_toMeasurable .., ?_, ?_⟩
  · rw [measure_toMeasurable]
    have m := (budget.image cv mv hu).trans
      (add_le_add size (ENNReal.ofReal_le_ofReal (show (∫ y, D y) ≤ A from cost)))
    apply ((measure_union_le ..).trans (add_le_add m (margins_size L na))).trans_eq
    rw [← ENNReal.ofReal_add nn na, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold A
    ring
  intro z hz off
  have out : z ∉ Y := fun h => off (subset_toMeasurable volume Y h)
  have eq : F.position u (F.label (z, u)) = z := F.position_label (z, u)
  have shift := (budget.shift hp hs' cv hu (F.label (z, u))).trans cost
  rw [eq] at shift
  have h := inside_margins (S := 0) (A := A) hz
    (by rw [zero_add]; exact fun j => out (Or.inr j)) shift
  exact ⟨h (by simp), fun j => out (Or.inl ⟨_, j, eq⟩)⟩

end SquarePacking.SquareCovering.Sharp
