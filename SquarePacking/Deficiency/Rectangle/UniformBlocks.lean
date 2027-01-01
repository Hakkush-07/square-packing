module

public import SquarePacking.Deficiency.Rectangle.Tall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Taller strips uniformly over all widths

Choose the loss in height first. A fixed multiplier M then works for
every sufficiently large height k, every width n ≥ k and every packing
within the waste budget. The same deleted heights serve the averaged
energy bound and all the blocks. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Filter Topology

namespace Tall

def budget (c : ℝ) (k : ℕ) := c * (k : ℝ) ^ (3 / 8 : ℝ)

variable {c : ℝ}

theorem growth (pc : 0 < c) : Tendsto (budget c) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop pc

theorem units (pc : 0 < c) {k : ℕ} (hk : 0 < k) :
    budget c k / rate (budget c k) = c ^ (8 / 3 : ℝ) * k := by
  have pe : 0 < budget c k := by unfold budget; positivity
  have eq : budget c k * budget c k ^ (5 / 3 : ℝ) = budget c k ^ (8 / 3 : ℝ) := by
    rw [show (8 / 3 : ℝ) = 1 + 5 / 3 by norm_num, Real.rpow_add pe, Real.rpow_one]
  rw [rate, one_div, div_inv_eq_mul, eq, budget, Real.mul_rpow pc.le (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg _), show (3 / 8 : ℝ) * (8 / 3) = 1 by norm_num,
    Real.rpow_one]

theorem height_fraction (pc : 0 < c) :
    Tendsto (fun k : ℕ => (height (budget c k) : ℝ) / k) atTop (𝓝 0) := by
  have lim := ((height_rate.div_atTop tendsto_id).const_mul (c ^ (8 / 3 : ℝ))).comp (growth pc)
  rw [mul_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have pe : 0 < budget c k := by unfold budget; positivity
  have pr : 0 < rate (budget c k) := by unfold rate; positivity
  have eq := (div_eq_iff pr.ne').mp (units pc hk)
  change c ^ (8 / 3 : ℝ) * (height (budget c k) * rate (budget c k) / budget c k) = _
  field_simp
  linear_combination -(height (budget c k) : ℝ) * eq

theorem exceptional_limit (pc : 0 < c) (C : ℝ) {M : ℝ} (pm : 0 < M) :
    Tendsto (fun k : ℕ =>
      let E := budget c k
      (24 * height E + C * E / (M * rate E)) / k)
      atTop (𝓝 (C * c ^ (8 / 3 : ℝ) / M)) := by
  have lim := ((height_fraction pc).const_mul 24).add_const (C * c ^ (8 / 3 : ℝ) / M)
  rw [mul_zero, zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have pe : 0 < budget c k := by unfold budget; positivity
  have pr : 0 < rate (budget c k) := by unfold rate; positivity
  have eq := (div_eq_iff pr.ne').mp (units pc hk)
  dsimp only
  field_simp
  linear_combination -C * eq

end Tall

/-- Finite strips at the deficiency scale, before the cut and the peak
argument. Both errors can be made small after fixing M. -/
theorem uniform_blocks :
    ∃ C G : ℝ, 1 ≤ C ∧ 1 ≤ G ∧ ∀ {c η : ℝ}, 0 < c → 0 < η →
    ∀ᶠ M : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
      let E := Tall.budget c k
      let h := Tall.height E
      let e := M * Tall.rate E
      let s := Tall.size C M E
      let T := Tall.travel C G M E
      let Z := G * s
      ∀ {m n : ℕ} (P : Packing (Fin m) n k), k ≤ n → P.waste ≤ E →
        ∀ {p : ℕ} (Q : Packing (Fin p) n n), SquareExtension P Q →
        ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (η * k) ∧
          (∃ F : Transport Q, ∀ y ∈ Icc (0 : ℝ) k, y ∉ U →
            tubeEnergy F y h ≤ ENNReal.ofReal s) ∧
          ∀ a : ℕ, (∃ y ∈ rows a h, y ∈ Icc (0 : ℝ) k ∧ y ∉ U) →
            ∃ B : WideBlock Q k a h s e T Z,
              (∑ j ∈ Finset.range n, B.r j) ≤ η ∧
              Columns.trimming B.L B.ph ≤ η * Tall.rate E := by
  obtain ⟨C, G, lc, lg, blocks⟩ := wide_blocks
  refine ⟨C, G, lc, lg, ?_⟩
  intro c η pc pη
  have loss : Tendsto (fun M : ℝ => C * c ^ (8 / 3 : ℝ) / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), loss.eventually (gt_mem_nhds pη)] with M pm small
  have grow := Tall.growth pc
  filter_upwards [eventually_gt_atTop 0, grow.eventually (Tall.ready C G M pm),
    (Tall.exceptional_limit pc C pm).eventually (gt_mem_nhds small),
    ((Tall.relative_limit C G M).comp grow).eventually (gt_mem_nhds pη),
    ((Tall.trimming_limit C G M).comp grow).eventually (gt_mem_nhds pη)]
    with k hk ok height rel trim
  intro E h e s T Z m n P le waste p Q ext
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have pe : 0 < E := by unfold E Tall.budget; positivity
  have pr : 0 < Tall.rate E := by unfold Tall.rate; positivity
  obtain ⟨U, mu, bound, tube, arrays⟩ := blocks Q le (ext.waste.trans_le waste) ok
  refine ⟨U, mu, bound.trans (ENNReal.ofReal_le_ofReal ((div_lt_iff₀ pk).mp height).le),
    tube, ?_⟩
  intro a hit
  obtain ⟨B⟩ := arrays a hit
  exact ⟨B, B.relative.budget.trans rel.le, B.trim.trans ((div_lt_iff₀ pr).mp trim).le⟩

end SquarePacking.Deficiency.Rectangle
