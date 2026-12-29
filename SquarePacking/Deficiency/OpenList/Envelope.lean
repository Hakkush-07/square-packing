module

public import SquarePacking.Deficiency.OpenList.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! # The envelope of sampled magnitudes

At cap z keep the largest magnitude at most z, falling back to zero.
Appending a new highest level changes only the part above that level.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.OpenList

def envelope : List ℝ → ℝ → ℝ
  | [], _ => 0
  | x :: p, z => max (if |x| ≤ z then |x| else 0) (envelope p z)

def area (p : List ℝ) := ∫ z in (0 : ℝ)..1, envelope p z ^ 2

variable {p q : List ℝ} {x y z : ℝ}

theorem envelope_nonneg (p : List ℝ) (z : ℝ) : 0 ≤ envelope p z := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih => exact ih.trans (le_max_right _ _)

theorem le_envelope (hx : x ∈ p) (hz : |x| ≤ z) : |x| ≤ envelope p z := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    rw [envelope]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_of_le_left (by rw [ite_eq_left hz])
    · exact le_max_of_le_right (ih h)

theorem envelope_le (hy : 0 ≤ y) (h : ∀ x ∈ p, |x| ≤ z → |x| ≤ y) :
    envelope p z ≤ y := by
  induction p with
  | nil => exact hy
  | cons a p ih =>
    rw [envelope]
    refine max_le ?_ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    split
    · exact h a List.mem_cons_self ‹_›
    · exact hy

theorem envelope_mono (p : List ℝ) : Monotone (envelope p) :=
  fun _ _ h => envelope_le (envelope_nonneg _ _) fun _ hx hz => le_envelope hx (hz.trans h)

theorem integrable (p : List ℝ) :
    IntegrableOn (fun z => envelope p z ^ 2) (Icc 0 1) := by
  have mono : Monotone (fun z => envelope p z ^ 2) :=
    fun _ _ h => pow_le_pow_left₀ (envelope_nonneg _ _) (envelope_mono p h) _
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp mono.intervalIntegrable

theorem area_eq (p : List ℝ) : area p = ∫ z in Icc 0 1, envelope p z ^ 2 := by
  rw [area, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

@[simp] theorem area_nil : area [] = 0 := by simp [area, envelope]

/-- Only the nonzero magnitudes matter. In particular a record seen
several times only needs one representative in spatial order. -/
theorem area_mono (h : ∀ x ∈ p, x ≠ 0 → ∃ y ∈ q, |y| = |x|) : area p ≤ area q := by
  rw [area_eq, area_eq]
  refine setIntegral_mono_on (integrable p) (integrable q) measurableSet_Icc fun z _ =>
    pow_le_pow_left₀ (envelope_nonneg _ _) (envelope_le (envelope_nonneg _ _) ?_) 2
  intro x hx hz
  by_cases he : x = 0
  · simpa [he] using envelope_nonneg q z
  obtain ⟨y, hy, eq⟩ := h x hx he
  rw [← eq]
  exact le_envelope hy (eq.le.trans hz)

theorem area_levels (p : List ℝ) : area (levels p) = area p := by
  apply le_antisymm <;> apply area_mono
  · intro z hz _
    obtain ⟨x, hx, rfl⟩ := mem_levels.mp hz
    exact ⟨x, hx, (abs_abs _).symm⟩
  · intro x hx _
    exact ⟨|x|, mem_levels.mpr ⟨_, hx, rfl⟩, abs_abs _⟩

private theorem envelope_snoc (p : List ℝ) (y z : ℝ) :
    envelope (p ++ [y]) z = max (envelope p z) (if |y| ≤ z then |y| else 0) := by
  induction p with
  | nil => simp [envelope, max_comm]
  | cons a p ih => rw [List.cons_append, envelope, ih, envelope, max_assoc]

/-- Area added by a new top level y, with x the old top. This formula
also applies when y exceeds the cap interval or repeats x. -/
theorem area_snoc (hx : 0 ≤ x) (hxy : x ≤ y)
    (top : ∀ v ∈ p, |v| ≤ x) (hit : x = 0 ∨ x ∈ p) :
    area (p ++ [y]) = area p + (y ^ 2 - x ^ 2) * max (1 - y) 0 := by
  have hy := hx.trans hxy
  have e : (fun z => envelope (p ++ [y]) z ^ 2) = fun z =>
      envelope p z ^ 2 + (Ici y).indicator (fun _ => y ^ 2 - x ^ 2) z := by
    funext z
    rw [envelope_snoc, abs_of_nonneg hy]
    by_cases hz : y ≤ z
    · have he : envelope p z = x := by
        refine le_antisymm (envelope_le hx fun v hv _ => top v hv) ?_
        rcases hit with rfl | h
        · exact envelope_nonneg _ _
        · simpa only [abs_of_nonneg hx] using
            le_envelope h ((abs_of_nonneg hx).le.trans (hxy.trans hz))
      rw [indicator_of_mem (mem_Ici.mpr hz), ite_eq_left hz, he, max_eq_right hxy]
      ring
    · rw [indicator_of_notMem (mt mem_Ici.mp hz), ite_eq_right hz,
        max_eq_left (envelope_nonneg _ _), add_zero]
  have inter : Ici y ∩ Icc (0 : ℝ) 1 = Icc y 1 := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.trans h.1, h.2⟩⟩
  have ic : Integrable (fun _ : ℝ => y ^ 2 - x ^ 2) (volume.restrict (Icc 0 1)) :=
    continuous_const.integrableOn_Icc
  rw [area_eq, area_eq, e, integral_add (integrable p) (ic.indicator measurableSet_Ici),
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_comm]

end SquarePacking.Deficiency.OpenList
