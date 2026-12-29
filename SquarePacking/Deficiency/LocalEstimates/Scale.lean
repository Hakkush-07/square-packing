module

public import SquarePacking.WastedSpace.SharpWaste.RegularLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a path cutoff at the middle scale

For d = e² the box radius is 10 M / d. A cutoff c e and a neighborhood
budget c² / e give an arbitrarily small normalized box error at a cost
of order E / e in entering labels. Choose c independently of the packing.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste

theorem flat_scale {M α C : ℝ} (pm : 0 < M) (pa : 0 < α) (pc : 0 < C) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      2 * (10 * M / e ^ 2) + c ^ 2 / e ≤ (20 * M + 1) / e ^ 2 ∧
      (e ^ 2) ^ 2 * flatError C (10 * M / e ^ 2) (c * e) (c ^ 2 / e) ≤ α * M ^ 2 := by
  let T := 20 * M * (4 + 20 * M * (1 + 2 * Real.pi * (C + 40 * M)))
  have pt : 0 < T := by unfold T; positivity
  let c := min 1 (α * M ^ 2 / T)
  have p : 0 < c := lt_min zero_lt_one (by positivity)
  have s : c ≤ 1 := min_le_left ..
  have bound : c * T ≤ α * M ^ 2 := (le_div_iff₀ pt).mp (min_le_right ..)
  refine ⟨c, ⟨p, s⟩, ?_⟩
  intro e pe se
  have sq : c ^ 2 ≤ c := by nlinarith
  have cube : c ^ 3 ≤ c := (pow_le_of_le_one p.le s (by decide : 3 ≠ 0))
  constructor
  · field_simp
    linarith [mul_le_mul_of_nonneg_left se (sq_nonneg c)]
  calc
    _ = 20 * M * (4 * c + 20 * M *
        (c * e + 2 * Real.pi * (C * c ^ 3 + 40 * M * c ^ 2))) := by
      unfold flatError
      field_simp
      ring
    _ ≤ 20 * M * (4 * c + 20 * M *
        (c + 2 * Real.pi * (C * c + 40 * M * c))) := by
      have ce := mul_le_of_le_one_right p.le se
      gcongr
    _ = c * T := by unfold T; ring
    _ ≤ _ := bound

theorem label_width {A B M c e E w : ℝ} (pa : 0 < A) (pb : 0 < B) (pm : 0 < M)
    (pc : 0 < c) (pe : 0 < e) (se : e ≤ 1) (he : 1 ≤ E * e) (hw : w ≤ E) :
    let S := (20 * M + 1) / e ^ 2
    A * w / (c * e) + 2 * S * (A * w) / (c ^ 2 / e) + 2 * (S + B * E) ≤
      (A / c + 2 * (20 * M + 1) * A / c ^ 2 + 2 * (20 * M + 1 + B)) * E / e := by
  intro S
  have pos : 0 < E := pos_of_mul_pos_left (by linarith : 0 < E * e) pe.le
  have ps : 0 < S := by unfold S; positivity
  have ss : S ≤ (20 * M + 1) * E / e := by
    unfold S
    field_simp
    linarith
  have eb : B * E ≤ B * E / e := le_div_self (by positivity) pe se
  calc
    _ ≤ A * E / (c * e) + 2 * S * (A * E) / (c ^ 2 / e) +
        2 * ((20 * M + 1) * E / e + B * E / e) := by gcongr
    _ = _ := by unfold S; field_simp

end SquarePacking.Deficiency.LocalEstimates
