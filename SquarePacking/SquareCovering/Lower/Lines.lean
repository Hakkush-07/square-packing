module

public import SquarePacking.SquareCovering.Lower.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From local angle differences to bounds on entire rows and columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

theorem near_disk {x p : Point} (h : |x.1 - p.1| + |x.2 - p.2| ≤ 3) : x ∈ disk p 4 := by
  change dist (Complex.measurableEquivRealProd.symm x)
    (Complex.measurableEquivRealProd.symm p) < 4
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (h.trans_lt (by norm_num))

namespace Control

/-- Integrate the one-step comparison over the whole unit interval.
Consecutive steps then pay for disjoint intervals on the same line. -/
private theorem along (h : Control t L f) (hL : 0 ≤ L) (c : Covers t (rect L L))
    (X : ℝ → Point) (step : ∀ a b : ℝ, |a - b| ≤ 1 → X a ∈ disk (X b) 4)
    (hi : Integrable (f ∘ X)) (x a : ℝ) (label : Label t L (X x) a)
    (stop : ∃ N : ℕ, 0 < N ∧ X (x + N) ∉ rect L L) :
    orientationDist a 0 ≤ ∫ u, f (X u) := by
  have run (m : ℕ) (b : ℝ) (hb : Label t L (X (x + m)) b) (initial : m = 0 → a = b) :
      orientationDist a b ≤ ∫ u in x..(x + m), f (X u) := by
    induction m generalizing b with
    | zero => simp [initial rfl, orientationDist]
    | succ j ih =>
      let y := x + j
      let d := if j = 0 then a else ownerAngle t L (X y)
      have hd : Label t L (X y) d := by
        by_cases he : j = 0
        · simpa [d, he, y] using label
        · simpa [d, he] using c.label hL (X y)
      have h1 : orientationDist a d ≤ ∫ u in x..y, f (X u) := by
        exact ih d hd (fun he => by simp [d, he])
      rw [Nat.cast_succ, ← add_assoc] at hb ⊢
      have h2 : orientationDist d b ≤ ∫ u in y..y + 1, f (X u) := by
        rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + 1)]
        have comp (u : ℝ) (hu : u ∈ Ioc y (y + 1)) : orientationDist d b ≤ f (X u) :=
          h.compare (step _ _ (abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])))
            (step _ _ (abs_le.mpr (by dsimp [y] at *; constructor <;> linarith [hu.1, hu.2]))) hd hb
        have bound := setIntegral_mono_on
          (integrableOn_const (C := orientationDist d b) measure_Ioc_lt_top.ne)
          hi.integrableOn measurableSet_Ioc comp
        simpa [setIntegral_const, Real.volume_real_Ioc, Function.comp_def] using bound
      have add := intervalIntegral.integral_add_adjacent_intervals
        (a := x) (b := y) (c := y + 1) hi.intervalIntegrable hi.intervalIntegrable
      exact (orientationDist_triangle a d b).trans ((add_le_add h1 h2).trans_eq add)
  obtain ⟨N, hn, outside⟩ := stop
  have b := run N 0 (label_outside t hL outside) (fun he => (hn.ne' he).elim)
  rw [intervalIntegral.integral_of_le (by simp)] at b
  exact b.trans (setIntegral_le_integral hi (ae_of_all _ fun u => h.nonneg (X u)))

def row (f : Point → ℝ) (y : ℝ) := ∫ x, f (x, y)
def col (f : Point → ℝ) (x : ℝ) := ∫ y, f (x, y)

theorem row_nonneg (h : Control t L f) (y : ℝ) : 0 ≤ row f y :=
  integral_nonneg fun _ => h.nonneg _

theorem col_nonneg (h : Control t L f) (x : ℝ) : 0 ≤ col f x :=
  integral_nonneg fun _ => h.nonneg _

theorem rows (h : Control t L f) : Integrable (row f) ∧ (∫ y, row f y) = ∫ p, f p :=
  ⟨h.integrable.integral_prod_right, (integral_prod_symm f h.integrable).symm⟩

theorem cols (h : Control t L f) : Integrable (col f) ∧ (∫ x, col f x) = ∫ p, f p :=
  ⟨h.integrable.integral_prod_left, (integral_prod f h.integrable).symm⟩

/-- These bounds apply to every tile, even at points owned by another
tile. The two exceptional families of lines have measure zero. -/
theorem projections (h : Control t L f) (hL : 0 ≤ L) (c : Covers t (rect L L)) :
    ∀ᵐ p : Point, ∀ i, p ∈ (t i).closedTile →
      (t i).inclination ≤ col f p.1 ∧ (t i).inclination ≤ row f p.2 := by
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae,
    Measure.quasiMeasurePreserving_snd.ae hi.prod_left_ae] with p hc hr i hp
  rw [UnitSquare.inclination_eq_orientationDist]
  constructor
  · refine h.along hL c (fun y => (p.1, y)) ?_ hc p.2 _ (label_tile L hp) ?_
    · exact fun a b ab => near_disk (by simp; linarith)
    · obtain ⟨m, hm⟩ := exists_nat_gt (L - p.2)
      exact ⟨m + 1, Nat.succ_pos _, fun e => by push_cast at e; linarith [e.2.2]⟩
  · refine h.along hL c (fun x => (x, p.2)) ?_ hr p.1 _ (label_tile L hp) ?_
    · exact fun a b ab => near_disk (by simp; linarith)
    · obtain ⟨m, hm⟩ := exists_nat_gt (L - p.1)
      exact ⟨m + 1, Nat.succ_pos _, fun e => by push_cast at e; linarith [e.1.2]⟩

end Control

end SquarePacking.SquareCovering
