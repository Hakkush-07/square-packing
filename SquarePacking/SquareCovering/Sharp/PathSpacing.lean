module

public import SquarePacking.SquareCovering.Sharp.MovingBox
public import SquarePacking.SquareCovering.Sharp.ColumnScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform spacing from a second neighborhood of labels -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ H s r x B y z u : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

/-- A bound on a single interval controls both signs of a displacement.
The second label may be chosen by specifying its position at any section. -/
theorem TransportBound.spacing (budget : TransportBound t L δ H d F r D)
    (cv : ContDiff ℝ 1 v) {S h : ℝ} (ps : 0 < S) (room : h + B ≤ S)
    (charge : neighborhoodCost D S y ≤ B) (hu : u ∈ Icc s r)
    (gap : |F.position u z - F.position u y| ≤ h) :
    ∀ a ∈ Icc s r,
      |(F.position a z - F.position a y) - (F.position u z - F.position u y)| ≤ 2 * B := by
  have hit : F.position u z ∈ Icc (F.position u y - h) (F.position u y + h) :=
    ⟨by linarith [(abs_le.mp gap).1], by linarith [(abs_le.mp gap).2]⟩
  have sub := budget.covers (x := y) (a := F.position u y) (R := h) cv hu ps
    (by rw [sub_self, abs_zero, zero_add]; exact (add_le_add le_rfl charge).trans room)
  obtain ⟨w, hw, eq⟩ := sub hit
  obtain rfl := (F.strictMono_position u).injective eq
  have dist (a) (ha : a ∈ Icc s r) :
      |F.position a w - F.position a y - (w - y)| ≤ B := by
    have width {i j : ℝ} (le : i ≤ j) (lo : y - S ≤ i) (hi : j ≤ y + S) :=
      (budget.width cv le ha).trans ((setIntegral_mono_set budget.integrable.integrableOn
        (ae_of_all _ budget.nonneg) (Eventually.of_forall (Icc_subset_Icc lo hi))).trans charge)
    rcases le_total y w with h | h
    · exact width h (by linarith) hw.2
    rw [show F.position a w - F.position a y - (w - y) =
      -(F.position a y - F.position a w - (y - w)) by ring, abs_neg]
    exact width h hw.1 (by linarith)
  intro a ha
  rw [two_mul]
  exact (abs_sub_le _ (w - y) _).trans (add_le_add (dist a ha)
    ((abs_sub_comm ..).trans_le (dist u hu)))

/-- At scale e = x⁻²⁴ the two radii are x²⁶ and 2x⁴⁸. Their combined
exceptional width saves a factor x compared with integrated cost over e. -/
theorem two_neighborhoods (budget : TransportBound t L δ H d F r D)
    (cv : ContDiff ℝ 1 v) (hx : 1 ≤ x) (scale : H = 1 / x ^ 17)
    {E : ℝ} (cost : (∫ y, D y) ≤ E) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (8 * E * x ^ 23) ∧
      (∀ a ∈ Icc s r, volume (F.position a '' U) ≤ ENNReal.ofReal (9 * E * x ^ 23)) ∧
      ∀ y ∉ U, D y ≤ H ∧ neighborhoodCost D (x ^ 26) y ≤ x ^ 3 ∧
        ∀ u ∈ Icc s r, ∀ z, |F.position u z - F.position u y| ≤ x ^ 48 →
        ∀ a ∈ Icc s r,
          |(F.position a z - F.position a y) - (F.position u z - F.position u y)| ≤ 2 * x ^ 25 := by
  have px : 0 < x := by linarith
  have ne := (integral_nonneg budget.nonneg).trans cost
  obtain ⟨U, mu, su, near⟩ := select_neighborhoods (S := x ^ 26) (B := x ^ 3)
    (H := 1 / x ^ 17) budget.measurable budget.integrable budget.nonneg
    (by positivity) (by positivity) (by positivity) cost
  obtain ⟨V, mv, sv, far⟩ := select_neighborhoods (S := 2 * x ^ 48) (B := x ^ 25)
    (H := 1 / x ^ 17) budget.measurable budget.integrable budget.nonneg
    (by positivity) (by positivity) (by positivity) cost
  have size : volume (U ∪ V) ≤ ENNReal.ofReal (8 * E * x ^ 23) := by
    apply ((measure_union_le U V).trans (add_le_add su sv)).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 2 * E * x ^ 17 + 6 * E * x ^ 23 := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (power_mono hx
          (by decide : 17 ≤ 23)) ne]
  refine ⟨U ∪ V, mu.union mv, size, ?_, ?_⟩
  · intro a ha
    apply ((budget.image cv (mu.union mv) ha).trans
      (add_le_add size (ENNReal.ofReal_le_ofReal cost))).trans
    rw [← ENNReal.ofReal_add (by positivity) ne]
    apply ENNReal.ofReal_le_ofReal
    linarith only [le_mul_of_one_le_right ne (one_le_pow₀ hx (n := 23))]
  intro y hy
  obtain ⟨hu, hv⟩ := not_or.mp hy
  exact ⟨(near y hu).1.trans_eq scale.symm, (near y hu).2,
    fun u ht _ gap => budget.spacing cv (by positivity : 0 < 2 * x ^ 48)
      (by linarith [power_mono hx (by decide : 25 ≤ 48)] : x ^ 48 + x ^ 25 ≤ 2 * x ^ 48)
      (far y hv).2 ht gap⟩

end SquarePacking.SquareCovering.Sharp
