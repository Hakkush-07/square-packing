module

public import SquarePacking.Deficiency.WallSequence.Caps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-sided payment at the deficiency scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

/-- The factor converting the physical price into the wall coefficient
is exact on every board. -/
theorem scale_identity {c : ℝ} (p : Board c) (pc : 0 < c) (L : ℝ) :
    let X := p.E / (p.E ^ (-1 / 3 : ℝ)) ^ 2
    c ^ (-(8 / 3 : ℝ)) * (p.E / p.k * L) * X = L := by
  intro X
  have pe := p.positive
  have pk : 0 < (p.k : ℝ) := by
    obtain ⟨a, pa, ak, _⟩ := p.strict
    exact pa.trans ak
  have eq : p.E * X = c ^ (8 / 3 : ℝ) * p.k := by
    calc
      _ = p.E ^ (2 : ℕ) / (p.E ^ (-1 / 3 : ℝ)) ^ 2 := by unfold X; ring
      _ = p.E ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_mul_natCast pe.le, ← Real.rpow_natCast, ← Real.rpow_sub pe]
        norm_num
      _ = _ := by
        rw [p.scale, Real.mul_rpow pc.le (by positivity), ← Real.rpow_mul pk.le,
          show (3 / 8 : ℝ) * (8 / 3) = 1 by norm_num, Real.rpow_one]
  rw [Real.rpow_neg pc.le]
  have pos := Real.rpow_pos_of_pos pc (8 / 3)
  field_simp
  linear_combination L * eq

/-- Allow one εX for each of the two exclusion sets, the straight
primitive, and the energy missed by the chosen strips. -/
theorem tolerance {l b ξ : ℝ} (Y A : ℝ) (px : 0 < ξ) :
    ∃ ε > (0 : ℝ),
      (l + ε) * ((b + ε) / 2) + A * (14 * Y * ε + 4 * (l + ε) * ε) ≤ l * b / 2 + ξ := by
  let g := fun t : ℝ => (l + t) * ((b + t) / 2) + A * (14 * Y * t + 4 * (l + t) * t)
  have cg : Continuous g := by unfold g; fun_prop
  have atZero : g 0 < l * b / 2 + ξ := by unfold g; linarith
  have good := cg.continuousWithinAt (s := Ioi 0) (x := 0) (ge_mem_nhds atZero)
  obtain ⟨ε, pe, le⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (eventually_mem_set.mpr good)).exists
  exact ⟨ε, pe, le⟩

theorem payment {Y A ε ρ L B X p a z T : ℝ} (py : 0 < Y) (pa : 0 < A) (np : 0 ≤ p)
    (small : ρ ≤ 2 * ε) (eq : Y * p * X = L) (mid : a ≤ X * (B / 2))
    (width : z ≤ 4 * ε * X) (slack : L * (B / 2) + A * (14 * Y * ε + 4 * L * ε) ≤ T) :
    p * a + A * (2 * (5 * ε + ρ) + p * z) ≤ T / Y := by
  rw [le_div_iff₀ py]
  calc
    _ ≤ (p * (X * (B / 2)) + A * (2 * (5 * ε + 2 * ε) + p * (4 * ε * X))) * Y := by
      gcongr
    _ = L * (B / 2) + A * (14 * Y * ε + 4 * L * ε) := by rw [← eq]; ring
    _ ≤ _ := slack

theorem primitive_small {ε : ℝ} (pe : 0 < ε) (C : ℝ) :
    ∀ᶠ E : ℝ in atTop,
      let e := E ^ (-1 / 3 : ℝ)
      1 / Real.sqrt E ≤ E ^ (-1 / 12 : ℝ) / 2 ∧
      C * E * Real.sqrt E / ε ≤ ε * (E / e ^ 2) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 12)).eventually
      (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually
      (eventually_ge_atTop (C / ε ^ 2))] with E pos wide large
  intro e
  rw [Real.sqrt_eq_rpow]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num), ← Real.rpow_add pos,
      show (-1 / 12 : ℝ) + 1 / 2 = 5 / 12 by norm_num, one_mul]
    exact wide
  · have ep : 0 < e := Real.rpow_pos_of_pos pos _
    have big := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp large
    have simplify : e ^ 2 * E ^ (1 / 2 : ℝ) = (E ^ (1 / 6 : ℝ))⁻¹ := by
      change (E ^ (-1 / 3 : ℝ)) ^ 2 * _ = _
      rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos, ← Real.rpow_neg pos.le]
      norm_num
    rw [← mul_div_assoc, div_le_div_iff₀ pe (by positivity), mul_assoc, mul_comm (E ^ (1 / 2 : ℝ)),
      simplify]
    field_simp
    linarith

end SquarePacking.Deficiency.WallSequence
