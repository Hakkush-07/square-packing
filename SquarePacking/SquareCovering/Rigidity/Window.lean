module

public import SquarePacking.SquareCovering.Rigidity.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local squared oscillation from two paths through a square window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

variable {n m : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

def spanAt (x : ℝ) (m : ℕ) := Ioc (x - m) (x + m)

def window (z : Point) (m : ℕ) := spanAt z.1 m ×ˢ spanAt z.2 m

theorem measurable_window (z : Point) (m : ℕ) : MeasurableSet (window z m) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem span_length (x : ℝ) (m : ℕ) : volume.real (spanAt x m) = 2 * m := by
  rw [spanAt, Real.volume_real_Ioc, max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  ring

private theorem across {a b : ℝ} {v g : ℝ → ℝ} (e : b ∈ spanAt a m)
    (run : ∀ x ∈ Icc (a - m) (a - m + ((m + m : ℕ) : ℝ)),
      |g (a - m) - g x| ≤ ∫ u in Ioc (a - m) (a - m + ((m + m : ℕ) : ℝ)), v u) :
    |g b - g a| ≤ 2 * ∫ u in spanAt a m, v u := by
  rw [show a - m + ((m + m : ℕ) : ℝ) = a + m by push_cast; ring] at run
  have mid : a ∈ Icc (a - (m : ℝ)) (a + m) := by simp
  apply (abs_sub_le _ (g (a - m)) _).trans
  rw [abs_sub_comm (g b), two_mul]
  exact add_le_add (run b (Ioc_subset_Icc_self e)) (run a mid)

/-- Compare a point with the center by going first horizontally and
then vertically, and in the other order. The two bounds multiply to
give a separable majorant for the squared difference. -/
theorem window_oscillation (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (z : Point) (m : ℕ) (hx : Integrable fun y => f (z.1, y)) (hy : Integrable fun x => f (x, z.2))
    (small : (∫ p in window z m, f p) ≤ 1)
    (cx : 2 * (m : ℝ) * (∫ y in spanAt z.2 m, f (z.1, y)) ≤ 1)
    (cy : 2 * (m : ℝ) * (∫ x in spanAt z.1 m, f (x, z.2)) ≤ 1) :
    (∫ p in window z m, (meshTilt t L p - meshTilt t L z) ^ 2) ≤ 16 := by
  let I := spanAt z.1 m
  let J := spanAt z.2 m
  let X (x : ℝ) := ∫ y in J, f (x, y)
  let Y (y : ℝ) := ∫ x in I, f (x, y)
  let g := meshTilt t L
  have a (x : ℝ) (hi : Integrable fun y => f (x, y)) (y : ℝ) (e : y ∈ J) :
      |g (x, y) - g (x, z.2)| ≤ 2 * X x :=
    across (g := fun y => g (x, y)) (v := fun y => f (x, y)) e
      (fun _ hy' => on_column h hl c hi _ _ hy')
  have b (y : ℝ) (hi : Integrable fun x => f (x, y)) (x : ℝ) (e : x ∈ I) :
      |g (x, y) - g (z.1, y)| ≤ 2 * Y y :=
    across (g := fun x => g (x, y)) (v := fun x => f (x, y)) e
      (fun _ hx' => on_row h hl c hi _ _ hx')
  let P (x : ℝ) := X x + Y z.2
  let Q (y : ℝ) := Y y + X z.1
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  have localInt : Integrable f ((volume.restrict I).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hi.integrableOn
  have ix : IntegrableOn X I := localInt.integral_prod_left
  have iy : IntegrableOn Y J := localInt.integral_prod_right
  have sx : (∫ x in I, X x) ≤ 1 := by
    have eq := integral_prod _ localInt
    rw [Measure.prod_restrict] at eq
    exact eq.symm.trans_le small
  have sy : (∫ y in J, Y y) ≤ 1 := by
    have eq := integral_prod_symm _ localInt
    rw [Measure.prod_restrict] at eq
    exact eq.symm.trans_le small
  have ip : IntegrableOn P I := ix.add (integrableOn_const measure_Ioc_lt_top.ne)
  have iq : IntegrableOn Q J := iy.add (integrableOn_const measure_Ioc_lt_top.ne)
  have sp : (∫ x in I, P x) ≤ 2 := by
    unfold P
    rw [integral_add ix (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const,
      smul_eq_mul, show volume.real I = 2 * m from span_length _ _]
    exact (add_le_add sx cy).trans (by norm_num)
  have sq' : (∫ y in J, Q y) ≤ 2 := by
    unfold Q
    rw [integral_add iy (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const,
      smul_eq_mul, show volume.real J = 2 * m from span_length _ _]
    exact (add_le_add sy cx).trans (by norm_num)
  have cmp : ∀ᵐ p ∂volume.restrict (window z m), (g p - g z) ^ 2 ≤ 2 * P p.1 * (2 * Q p.2) := by
    filter_upwards [ae_restrict_mem (measurable_window z m),
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae),
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae hi.prod_left_ae)] with p hp vx vy
    have u : |g p - g z| ≤ 2 * P p.1 := by
      unfold P
      rw [mul_add]
      exact (abs_sub_le _ (g (p.1, z.2)) _).trans
        (add_le_add (a _ vx _ hp.2) (b _ hy _ hp.1))
    have v : |g p - g z| ≤ 2 * Q p.2 := by
      unfold Q
      rw [mul_add]
      exact (abs_sub_le _ (g (z.1, p.2)) _).trans
        (add_le_add (b _ vy _ hp.1) (a _ hx _ hp.2))
    rw [← sq_abs, sq]
    exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
  have prod := (ip.const_mul 2).mul_prod (iq.const_mul 2)
  rw [Measure.prod_restrict] at prod
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) prod cmp).trans
  rw [setIntegral_prod_mul (fun x => 2 * P x) (fun y => 2 * Q y),
    integral_const_mul, integral_const_mul]
  have nn : 0 ≤ ∫ y in J, Q y := integral_nonneg fun _ =>
    add_nonneg (integral_nonneg fun _ => h.nonneg _) (integral_nonneg fun _ => h.nonneg _)
  linarith only [mul_le_mul_of_nonneg_right sp nn, sq']

end Rigidity

end SquarePacking.SquareCovering
