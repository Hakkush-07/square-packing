module

public import SquarePacking.Deficiency.Rectangle.ColumnMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of comparing neighboring columns

Use the central half of the receiving column. At the height of a
neighboring tile a whole unit interval is close enough for the local
field estimate. This charges the comparison to a single column. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

private theorem near_line :
    ∃ K > (0 : ℝ), ∀ {m n : ℕ} (Q : Packing (Fin m) n n) {l u x : ℝ} (i : Fin m),
      (Q.tile i).center.2 ∈ Icc (l - 1) (u + 1) → (Q.tile i).inclination ≤ cap →
      |x - (Q.tile i).center.1| ≤ 2 → ∃ z ∈ buffer l u,
        |signedField Q.pinwheelCompletion cap (x, z) - (Q.tile i).signedAngle| ≤
          K * lineCost Q l u x := by
  obtain ⟨K, pk, near⟩ := exists_near_capField_error
  refine ⟨K, pk, ?_⟩
  intro m n Q l u x i cy small dx
  let I := unit (Q.tile i).center.2
  let w := fun y => windowDensity Q.pinwheelCompletion (x, y)
  have sub : I ⊆ buffer l u := fun _ hy =>
    ⟨by linarith [cy.1, hy.1], by linarith [cy.2, hy.2]⟩
  have iw : IntegrableOn w (buffer l u) :=
    ((continuous_hole_charge _ 200).comp
      (continuous_const.prodMk continuous_id')).integrableOn_Icc
  have size : volume.real I = 1 := by simp [I, unit, Real.volume_real_Ioo]
  have fin : volume I ≠ ∞ := measure_Ioo_lt_top.ne
  obtain ⟨z, hz, ok⟩ := exists_le_setAverage ((measureReal_ne_zero_iff fin).mp
    (by rw [size]; norm_num)) fin (iw.mono_set sub)
  rw [setAverage_eq, size, inv_one, one_smul] at ok
  have dz : |(Q.tile i).center.2 - z| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hit : (Q.tile i).center ∈ disk (x, z) 4 := by
    let e := Complex.equivRealProdCLM.symm
    change dist (e (Q.tile i).center) (e (x, z)) < 4
    rw [dist_eq_norm]
    rw [abs_sub_comm] at dx
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_le_add dx dz).trans_lt
      (by norm_num))
  have hd := Q.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h := near _ hd cap_pos cap_range (.inl i) (x, z)
    ⟨_, hit, (Q.tile i).openTile_subset_closedTile (Q.tile i).center_mem_openTile⟩
  refine ⟨z, sub hz, ?_⟩
  rw [← signedCap_eq cap_range small]
  exact (Complex.abs_re_le_norm (capField Q.pinwheelCompletion cap (x, z) -
    capVector cap (Q.tile i))).trans (h.trans (mul_le_mul_of_nonneg_left
      ((wasteAt_le_windowDensity _ _).trans (ok.trans
        (setIntegral_mono_set iw (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
          (Filter.Eventually.of_forall sub)))) pk.le))

theorem neighbor_comparison {A : ℝ} (pa : 0 < A) :
    ∃ K > (0 : ℝ), ∀ {m n : ℕ} {Q : Packing (Fin m) n n} {l u B : ℝ} {b : ℕ → ℝ},
      Aligned Q l u B (index Q) → OnLines Q l u cap A → B ≤ cap / 2 →
      Peaks Q l u (index Q) b → ∀ j < n, (group Q l u (index Q) j).Nonempty →
        ∀ r < n, j ≤ r + 1 → r ≤ j + 1 → |b r| ≤ |b j| + K * load Q l u j := by
  obtain ⟨K, pk, near⟩ := near_line
  refine ⟨2 * (A + K), by positivity, ?_⟩
  intro m n Q l u B b al lines low peak j hj nonempty r hr left right
  rcases peak.witness r with ⟨zr, _⟩ | ⟨i, hi, er⟩
  · rw [zr, abs_zero]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (load_nn ..))
  rcases peak.witness j with ⟨_, empty⟩ | ⟨v, hv, ej⟩
  · exact (nonempty.ne_empty empty).elim
  have c := al.individual hr hi
  have small := (peak.cap r i hi).trans
    ((al.cap peak hr).trans (low.trans (half_le_self cap_pos.le)))
  have cmp (x) (hx : x ∈ half j) : |b j - b r| ≤ (A + K) * lineCost Q l u x := by
    have dx : |x - (Q.tile i).center.1| ≤ 2 := by
      have L : (j : ℝ) ≤ r + 1 := by exact_mod_cast left
      have R : (r : ℝ) ≤ j + 1 := by exact_mod_cast right
      have a := abs_le.mp ((le_add_of_nonneg_right (Q.tile i).inclination_nonneg).trans c)
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, a.1, a.2, al.small]
    obtain ⟨z, hz, h⟩ := near Q i (Finset.mem_filter.mp hi).2.1 small dx
    rw [ej, er, add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (al.compare lines low hj hv hx hz) h)
  have ic := (density_eq Q l u).1.mono_set (half_subset hj)
  have h := setIntegral_mono_on (integrableOn_const (show volume (half j) ≠ ∞ from
    measure_Icc_lt_top.ne)) (ic.const_mul (A + K)) measurableSet_Icc cmp
  rw [setIntegral_const, smul_eq_mul, half_width, integral_const_mul, abs_sub_comm] at h
  unfold load
  linarith only [h, abs_sub_abs_le_abs_sub (b r) (b j)]

end Columns

end SquarePacking.Deficiency.Rectangle
