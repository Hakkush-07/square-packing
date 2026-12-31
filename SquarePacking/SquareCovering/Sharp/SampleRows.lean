module

public import SquarePacking.SquareCovering.Sharp.SampleArea
public import SquarePacking.SquareCovering.Sharp.CoveringPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # One exceptional set of physical heights for both observation spans -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L x δ M α C : ℝ} {p : Point}

private theorem test_row (flat : FlatAt t L .horizontal p (x ^ 25) (C * x ^ 45))
    (hx : 1 ≤ x) (radius : 10 * M ≤ x) (hm : 0 < M) (ha : 0 < α)
    (small : C / (α * M ^ 2) ≤ x) :
    horizontalFlat (complete t L) M (1 / x ^ 24) α p := by
  have px : 0 < x := by linarith
  have room : 10 * M / (1 / x ^ 24) ≤ x ^ 25 := by
    rw [div_div_eq_mul_div, div_one, pow_succ' x 24]
    exact mul_le_mul_of_nonneg_right radius (by positivity)
  obtain ⟨b, cost⟩ := flat
  refine ⟨b, ?_⟩
  have ii := character_distance (measurable_character t L .horizontal)
    (fun _ => norm_axialPhase ..) b p (x ^ 25)
  have sub := setIntegral_mono_set ii (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall (box_mono p room))
  apply (mul_le_mul_of_nonneg_left (sub.trans cost) (sq_nonneg (1 / x ^ 24))).trans
  rw [show (1 / x ^ 24) ^ 2 * (C * x ^ 45) = C / x ^ 3 by field_simp]
  exact (div_le_iff₀ (by positivity)).mpr (((div_le_iff₀ (by positivity)).mp
    (small.trans (le_self_pow₀ hx (by decide : (3 : ℕ) ≠ 0)))).trans_eq (mul_comm ..))

/-- Work in physical heights at any sampled column. Removing the image of
the bad labels and the two margins suffices for all later shifts. -/
theorem regular_rows (hm : 10 ≤ M) (ha : 0 < α) :
    ∃ X ≥ (5 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      X ≤ x → 0 < δ → δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      ∀ᵐ s : ℝ, s ≤ -(x ^ 25 + 11) → ∀ r ≥ L + (x ^ 25 + 11),
      ∀ F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s,
      let E := transportFactor * (n - L ^ 2 : ℝ)
      ∃ D : ℝ → ℝ, TransportBound t L δ (1 / x ^ 17) .horizontal F r D ∧
        (∫ y, D y) ≤ E ∧ ∀ a ∈ Icc 0 L, ∃ V : Set ℝ, MeasurableSet V ∧
        volume V ≤ ENNReal.ofReal (9 * E * x ^ 23 + 2 * (x ^ 26 + E)) ∧
        ∀ y ∈ Icc 0 L, y ∉ V → D (F.label (y, a)) ≤ 1 / x ^ 17 ∧
          (∀ u ∈ Icc (-10) (L + 10),
            horizontalFlat (complete t L) M (1 / x ^ 24) α (u, move F a u y)) ∧
          (∀ z, |z - y| ≤ x ^ 48 → ∀ u ∈ Icc (-10) (L + 10),
            |(move F a u z - move F a u y) - (z - y)| ≤ 2 * x ^ 25) := by
  obtain ⟨C, _, paths⟩ := good_paths
  refine ⟨max 5 (max (10 * M) (C / (α * M ^ 2))), le_max_left .., ?_⟩
  intro n t L x δ c hl opt large hp hd small
  obtain ⟨hx, more⟩ := max_le_iff.mp large
  obtain ⟨radius, tiny⟩ := max_le_iff.mp more
  have px : 0 < x := by linarith
  have hs' : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  obtain ⟨K, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs' .horizontal).1
  filter_upwards [paths c hl opt hx hp hd small .horizontal] with s good
  intro hs r hr F E
  have pos : 0 < x ^ 25 := by positivity
  have reach : Icc (-10) (L + 10) ⊆ Icc s r :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨D, U, budget, cost, _, _, image, valid⟩ := good
    (by linarith) r (by linarith) F
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans cost
  refine ⟨D, budget, cost, ?_⟩
  intro a ha'
  have hsa := reach (show a ∈ Icc (-10) (L + 10) from
    ⟨by linarith [ha'.1], by linarith [ha'.2]⟩)
  let V := F.position a '' U ∪ margins L (x ^ 26 + E)
  refine ⟨toMeasurable volume V, measurableSet_toMeasurable .., ?_, ?_⟩
  · rw [measure_toMeasurable, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans
      (add_le_add (image a hsa) (margins_size _ (by positivity)))
  intro y hy out
  let j := F.label (y, a)
  have eq : F.position a j = y := F.position_label (y, a)
  have off : y ∉ V := fun h => out (subset_toMeasurable volume V h)
  obtain ⟨dy, _, space, flat⟩ := valid j (fun h => off (Or.inl ⟨j, h, eq⟩))
  have shift := (budget.shift hp hs' cv hsa j).trans cost
  rw [eq] at shift
  have inside := inside_margins (S := x ^ 26) hy (fun h => off (Or.inr h)) shift
  refine ⟨dy, ?_, ?_⟩
  · intro u hu
    apply test_row _ (by linarith) radius (by linarith) ha tiny
    exact flat inside u (Icc_subset_Icc (by linarith [hu.1]) (by linarith [hu.2]))
  intro z hz u hu
  have ez : F.position a (F.label (z, a)) = z := F.position_label (z, a)
  have gap := space a hsa (F.label (z, a)) (by rwa [ez, eq]) u (reach hu)
  rwa [ez, eq] at gap

end SquarePacking.SquareCovering.Sharp
