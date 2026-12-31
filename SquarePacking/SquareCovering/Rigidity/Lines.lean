module

public import SquarePacking.SquareCovering.Lower.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Line estimates for the sampled tilt on finite and infinite intervals -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

private theorem near_sample {x p : Point} (h : |x.1 - p.1| + |x.2 - p.2| ≤ 1) :
    pixel (⌊x.1⌋, ⌊x.2⌋) ∈ disk p 4 := by
  have close (a b : ℝ) : |(⌊a⌋ : ℝ) + 1 / 2 - b| ≤ |a - b| + 1 / 2 := by
    obtain ⟨u,v⟩ := abs_le.mp (le_refl |a - b|)
    exact abs_le.mpr (by constructor <;> linarith [Int.floor_le a, Int.lt_floor_add_one a])
  apply near_disk
  simp only [pixel]
  linarith only [close x.1 p.1, close x.2 p.2, h]

/-- Each unit step pays for the difference of any two samples in the step.
This also handles the last, possibly incomplete, step of a path. -/
private theorem along (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (X : ℝ → Point) (step : ∀ a b : ℝ, |a - b| ≤ 1 →
      |(X a).1 - (X b).1| + |(X a).2 - (X b).2| ≤ 1)
    (hi : Integrable (f ∘ X)) (a : ℝ) (m : ℕ) {y : ℝ} (hy : y ∈ Icc a (a + m)) :
    |meshTilt t L (X a) - meshTilt t L (X y)| ≤ ∫ u in Ioc a (a + m), f (X u) := by
  rw [← intervalIntegral.integral_of_le (by simp : a ≤ a + (m : ℝ))]
  induction m generalizing y with
  | zero =>
    simp at hy
    simp [hy]
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc] at hy ⊢
    let z := a + j
    let b := min y z
    have hb : b ∈ Icc a z := ⟨le_min hy.1 (by simp [z]), min_le_right ..⟩
    have last : |meshTilt t L (X b) - meshTilt t L (X y)| ≤
        ∫ u in z..z + 1, f (X u) := by
      rw [intervalIntegral.integral_of_le (by linarith : z ≤ z + 1)]
      rcases le_or_gt y z with e | e
      · rw [show b = y from min_eq_left e, sub_self, abs_zero]
        exact integral_nonneg fun _ => h.nonneg _
      have comp (u : ℝ) (hu : u ∈ Ioc z (z + 1)) :
          |meshTilt t L (X b) - meshTilt t L (X y)| ≤ f (X u) := by
        have l : y ≤ z + 1 := hy.2
        have v := near_sample (step b u (abs_le.mpr
          (by rw [show b = z from min_eq_right e.le]; constructor <;> linarith [hu.1, hu.2])))
        have w := near_sample (step y u (abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])))
        let q (d : ℝ) : UnitSquare := ⟨X d, sample t L (X d)⟩
        have cmp : orientationDist (q b).angle (q y).angle ≤ f (X u) :=
          h.compare v w (c.label hl _) (c.label hl _)
        have r := (abs_inclination_sub_le (q b) (q y)).trans cmp
        simp only [UnitSquare.inclination_eq_orientationDist] at r
        exact r
      have bound := setIntegral_mono_on
        (integrableOn_const (C := |meshTilt t L (X b) - meshTilt t L (X y)|) measure_Ioc_lt_top.ne)
        hi.integrableOn measurableSet_Ioc comp
      simpa [setIntegral_const, Real.volume_real_Ioc, Function.comp_def] using bound
    have add := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := z) (c := z + 1) hi.intervalIntegrable hi.intervalIntegrable
    exact (abs_sub_le _ (meshTilt t L (X b)) _).trans ((add_le_add (ih hb) last).trans_eq add)

theorem on_column (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    {x : ℝ} (hi : Integrable fun y => f (x, y)) (a : ℝ) (m : ℕ)
    {y : ℝ} (hy : y ∈ Icc a (a + m)) :
    |meshTilt t L (x, a) - meshTilt t L (x, y)| ≤ ∫ u in Ioc a (a + m), f (x, u) :=
  along h hl c (fun v => (x, v)) (by simp) hi a m hy

theorem on_row (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    {y : ℝ} (hi : Integrable fun x => f (x, y)) (a : ℝ) (m : ℕ)
    {x : ℝ} (hx : x ∈ Icc a (a + m)) :
    |meshTilt t L (a, y) - meshTilt t L (x, y)| ≤ ∫ u in Ioc a (a + m), f (u, y) :=
  along h hl c (fun v => (v, y)) (by simp) hi a m hx

private theorem to_exterior (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (X : ℝ → Point) (step : ∀ a b : ℝ, |a - b| ≤ 1 →
      |(X a).1 - (X b).1| + |(X a).2 - (X b).2| ≤ 1)
    (hi : Integrable (f ∘ X)) (a : ℝ)
    (off : ∀ b, L + 1 < b → pixel (⌊(X b).1⌋, ⌊(X b).2⌋) ∉ rect L L) :
    meshTilt t L (X a) ≤ ∫ u, f (X u) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (L + 1 - a)
  have r := along h hl c X step hi a m (show a + m ∈ Icc a (a + m) by simp)
  have eq : meshTilt t L (X (a + m)) = 0 := by
    simp only [meshTilt, sample, mesh, ownerAngle_off (off _ (by linarith : L + 1 < a + m)),
      orientationDist, dist_self, zero_div]
  rw [eq, sub_zero] at r
  exact (le_abs_self _).trans (r.trans
    (setIntegral_le_integral hi (ae_of_all _ fun _ => h.nonneg _)))

/-- For almost every row the same bound holds at every abscissa. -/
theorem row_bound (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L)) :
    ∀ᵐ y : ℝ, ∀ x, meshTilt t L (x, y) ≤ row f y := by
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  filter_upwards [hi.prod_left_ae] with y hy x
  refine to_exterior h hl c (fun u => (u, y)) (by simp) hy x ?_
  intro b hb he
  have right : (⌊b⌋ : ℝ) + 1 / 2 ≤ L := he.1.2
  linarith only [right, hb, Int.lt_floor_add_one b]

theorem col_bound (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L)) :
    ∀ᵐ x : ℝ, ∀ y, meshTilt t L (x, y) ≤ col f x := by
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  filter_upwards [hi.prod_right_ae] with x hx y
  refine to_exterior h hl c (fun u => (x, u)) (by simp) hx y ?_
  intro b hb he
  have top : (⌊b⌋ : ℝ) + 1 / 2 ≤ L := he.2.2
  linarith only [top, hb, Int.lt_floor_add_one b]

end Rigidity

end SquarePacking.SquareCovering
