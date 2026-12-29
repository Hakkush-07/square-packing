module

public import SquarePacking.Deficiency.StripCover.Reading
public import SquarePacking.Deficiency.StripCover.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise transfer to a phase test on a retained row -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open WastedSpace.SharpWaste

variable {n k a h : ℕ} {P : Packing (Fin n) k k} {c : ℕ → Ordered.Arc}
  {col : Fin n → ℕ} {τ e r : ℕ → ℝ} {m y η δ ν : ℝ}

/-- The local error is charged once along the entire row. -/
structure RowBound (P : Packing (Fin n) k k) (y η : ℝ) (D : ℝ → ℝ) : Prop where
  integrable : Integrable D
  nonneg : ∀ x, 0 ≤ D x
  cost : (∫ x, D x) ≤ η
  miss : ∀ x, (x, y) ∈ rect k k → (∀ i, (x, y) ∉ (P.tile i).openTile) → 1 ≤ D x
  field : ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ i x, (x, y) ∈ (P.tile i).openTile →
    min (P.tile i).inclination δ ≤ ‖capField P.pinwheelCompletion δ (x, y)‖ + D x

theorem good_rows :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k) {η : ℝ}, 0 < η →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * P.waste / η) ∧
        ∀ y ∉ U, ∃ D, RowBound P y η D := by
  obtain ⟨C, pc, cut⟩ := row_errors
  refine ⟨C, pc, ?_⟩
  intro n k P η pos
  obtain ⟨U, D, mu, size, nn, good, miss, field⟩ := cut P pos
  refine ⟨U, mu, size, fun y hy => ⟨fun x => D (x, y), (good y hy).1, fun x => nn _,
    (good y hy).2, fun x => miss _, fun pd sd i x => field pd sd i _⟩⟩

def lowTilt (P : Packing (Fin n) k k) (δ ν y x : ℝ) :=
  min ‖capField P.pinwheelCompletion δ (x, y)‖ ν

def cellError (c : ℕ → Ordered.Arc) (τ e r : ℕ → ℝ) (B K : ℝ) (j : ℕ) :=
  B * e j + K * |(c (j + 1)).tilt| * (τ j + r j)

variable {B K x : ℝ} {f : ℝ → ℝ} {D : ℝ → ℝ} {j : ℕ}

private theorem transfer_value (test : Ordered.Test f B K) {z v a g d e t : ℝ}
    (w : ℤ) (close : |z - (v + w)| ≤ t)
    (b : |a| ≤ g + (e + d)) (ne : 0 ≤ e) (nd : 0 ≤ d) :
    |a| * f v ≤ B * e + K * |a| * t + (g * f z + B * d) := by
  have eq : f (v + w) = f v := by simpa using test.periodic.int_mul w v
  have diff := (test.slope z (v + w)).trans (mul_le_mul_of_nonneg_left close test.slope_nonneg)
  rw [eq] at diff
  have est := mul_le_mul_of_nonneg_right b (test.nonneg z)
  have up := mul_le_mul_of_nonneg_left (test.bounded z) (add_nonneg ne nd)
  linarith only [est, up, mul_le_mul_of_nonneg_left (abs_le.mp diff).1 (abs_nonneg a)]

/-- On central cells a point either pays the gap charge or reads off
the phase of an actual tile. Only the column tilt needs to be below ν. -/
theorem Alignment.pointwise (A : Alignment P c a h col τ e r m)
    (row : RowBound P y η D) (hy : y ∈ rows a h) (inside : a + h ≤ k)
    (nm : 0 ≤ m) (pd : 0 < δ) (sd : δ ≤ Real.pi / 8) (nv : 0 ≤ ν) (vd : ν ≤ δ)
    (jk : j < k) (cap : |(c (j + 1)).tilt| ≤ ν) (nr : 0 ≤ τ j + r j)
    (test : Ordered.Test f B K) (hx : x ∈ core j m) :
    |(c (j + 1)).tilt| * f (c (j + 1)).start ≤
      cellError c τ e r B K j + (lowTilt P δ ν y x * f (rowLift P y x) + B * D x) := by
  have ng : 0 ≤ lowTilt P δ ν y x := le_min (norm_nonneg _) nv
  have ne := A.nonneg j jk
  by_cases member : ∃ i, (x, y) ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := member
    obtain ⟨sel, rfl⟩ := A.identify hx hy hi
    obtain ⟨w, ph⟩ := A.read_phase sel hi
    apply transfer_value test w ph _ ne (row.nonneg x)
    have lower := row.field pd sd i x hi
    have b := A.estimate i sel
    unfold lowTilt
    rw [min_add]
    refine le_min ?_ (cap.trans (le_add_of_nonneg_right (add_nonneg ne (row.nonneg _))))
    rcases le_total (P.tile i).inclination δ with l | l
    · rw [min_eq_left l] at lower
      linarith only [lower, b]
    rw [min_eq_right l] at lower
    linarith only [lower, cap, vd, ne]
  have hz : (x, y) ∈ rect k k := by
    have lj : (j : ℝ) + 1 ≤ k := by exact_mod_cast jk
    have ah : (a : ℝ) + h ≤ k := by exact_mod_cast inside
    obtain ⟨l, u⟩ := hx
    obtain ⟨b, t⟩ := hy
    exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith⟩,
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) a], by linarith⟩⟩
  have one := row.miss x hz (not_exists.mp member)
  have le : |(c (j + 1)).tilt| ≤ D x := by linarith [Real.pi_le_four]
  have nb := test.bound_nonneg
  have nk := test.slope_nonneg
  have err : 0 ≤ cellError c τ e r B K j := by unfold cellError; positivity
  apply le_add_of_nonneg_of_le err
  apply le_add_of_nonneg_of_le (mul_nonneg ng (test.nonneg _))
  rw [mul_comm B]
  exact mul_le_mul le (test.bounded _) (test.nonneg _) (row.nonneg _)

end SquarePacking.Deficiency.StripCover
