module

public import SquarePacking.SquareCovering.Sharp.BandTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fourfold tilt band has area of order at most E² divided by u to the power 3/2 -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

private theorem one_direction (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    {k W : ℝ} (pk : 0 < k) (sk : k ≤ 1 / 16)
    (ps : 0 < s) (ss : s ≤ 1 / 16) (ew : (n - L ^ 2 : ℝ) ≤ W) (large : 1 ≤ W * s)
    {P : ℝ} (pp : 0 < P)
    (proj : ∃ X Y : ℝ → ℝ, Integrable X ∧ Integrable Y ∧ (∀ x, 0 ≤ X x) ∧
      (∀ y, 0 ≤ Y y) ∧ (∫ x, X x) ≤ P * (n - L ^ 2 : ℝ) ∧ (∫ y, Y y) ≤ P * (n - L ^ 2 : ℝ) ∧
      ∀ p : Point, envelope t p ≤ X p.1 ∧ envelope t p ≤ Y p.2)
    (d : TransportDirection) :
    ∃ Z : Set Point, volume Z ≤ ENNReal.ofReal (P * widthFactor transportFactor k * W ^ 2 / s ^ 3) ∧
      ∀ p ∈ rect L L, s ^ 2 ≤ ownerTilt t L p → p ∉ Z →
        FlatAt t L d p (bandRadius s)
          (windowCost t L K (bandRadius s) (k * s) (bandBudget k s) p) := by
  obtain ⟨X, Y, ix, iy, nx, ny, mx, my, dom⟩ := proj
  obtain ⟨A, ia, na, ma, bound⟩ : ∃ A : ℝ → ℝ, Integrable A ∧ (∀ x, 0 ≤ A x) ∧
      (∫ x, A x) ≤ P * (n - L ^ 2 : ℝ) ∧ ∀ p, ownerTilt t L (d.physical p) ≤ A p.2 := by
    cases d with
    | vertical => exact ⟨Y, iy, ny, my, fun p => (owner_envelope c hl p).trans (dom p).2⟩
    | horizontal => exact ⟨X, ix, nx, mx, fun p =>
        (owner_envelope c hl p.swap).trans (dom p.swap).1⟩
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have nw := ne.trans ew
  have pr : 0 < bandRadius s := by unfold bandRadius; positivity
  have ss' : s ≤ 1 := by linarith
  obtain ⟨hh, room⟩ := band_room pk sk ps ss'
  obtain ⟨U, mu, size, flat⟩ := moving_sections c hl opt hk h (mul_pos pk ps) hh
    (by positivity) pr (by unfold bandBudget; positivity) room d
  have cost := band_width pk ps ss' transportFactor_pos ne ew large
  have meas := projected_area (owner_measurable t L) ia na bound mu
    (fun y hy => (size y hy).trans (ENNReal.ofReal_le_ofReal cost)) (sq_pos_of_pos ps)
  refine ⟨_, meas.trans ?_, fun p hp tilt out => ?_⟩
  · apply le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (ma.trans (mul_le_mul_of_nonneg_left ew pp.le)) (sq_nonneg s))) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  · have hit : d.physical.symm p ∈ rect L L := (rect_in_sections d L _).mp (by simpa)
    simpa using flat _ hit (fun bad => out ⟨hp, tilt, bad⟩)

/-- Equation (2.1) at u = s². The allowance W can be any upper bound on the
excess with W s ≥ 1. No asymptotic assumptions on the board are needed. -/
theorem tilt_band :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L s W : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < s → s ≤ 1 / 16 →
      (n - L ^ 2 : ℝ) ≤ W → 1 ≤ W * s →
      volume {p | ownerTilt t L p ∈ Icc (s ^ 2) (4 * s ^ 2)} ≤
        ENNReal.ofReal (C * W ^ 2 / s ^ 3) := by
  obtain ⟨K, hk, control⟩ := mass_control
  obtain ⟨P, pp, proj⟩ := projection
  obtain ⟨k, pk, sk, ok⟩ := band_cutoff (sourceFactor K)
  obtain ⟨τ, pt, tol⟩ := tolerance (by norm_num : (0 : ℝ) < 1 / 4)
  let A := centerCost K (1 / 4) τ
  let B := P * widthFactor transportFactor k
  have a : 0 ≤ A := mul_nonneg (by positivity)
    (mul_nonneg (weight_pos hk.le).le ENNReal.toReal_nonneg)
  have b : 0 < B := by
    have := transportFactor_pos
    unfold B widthFactor
    positivity
  refine ⟨A + 2 * B, by positivity, ?_⟩
  intro n t L s W c hl opt ps ss ew large
  have h := control hl c
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have nw := ne.trans ew
  obtain ⟨Z, _, size, good⟩ := good_centers c hl hk.le h (sq_pos_of_pos ps)
    (by nlinarith) (by norm_num : (0 : ℝ) < 1 / 4) pt
  have dir := one_direction c hl opt hk.le h pk sk ps ss ew large pp (proj c hl opt).2
  obtain ⟨X, sx, fx⟩ := dir .horizontal
  obtain ⟨Y, sy, fy⟩ := dir .vertical
  have sub : {p | ownerTilt t L p ∈ Icc (s ^ 2) (4 * s ^ 2)} ⊆ Z ∪ (X ∪ Y) := by
    intro p tilt
    have hit : p ∈ rect L L := by
      by_contra out
      exact (sq_pos_of_pos ps).not_ge (tilt.1.trans_eq (owner_off out))
    by_contra out
    apply band_obstruction c hl opt hk.le h pk ok ps ss tol (good p (fun q => out (Or.inl q))) tilt
    intro d
    cases d with
    | horizontal => exact fx p hit tilt.1 (fun q => out (Or.inr (Or.inl q)))
    | vertical => exact fy p hit tilt.1 (fun q => out (Or.inr (Or.inr q)))
  apply (measure_mono sub).trans ((measure_union_le ..).trans
    ((add_le_add size ((measure_union_le ..).trans (add_le_add sx sy))).trans ?_))
  change ENNReal.ofReal (A * _ / _) + (ENNReal.ofReal (B * _ / _) + ENNReal.ofReal (B * _ / _)) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have cmp := ew.trans (le_mul_of_one_le_right nw large)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left cmp a]

end SquarePacking.SquareCovering.Sharp
