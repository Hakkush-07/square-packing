module

public import SquarePacking.SquareCovering.Sharp.RowEnergy
import Mathlib.Tactic.Linarith

/-! # A common exceptional set for both coordinate directions -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Control Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- The angle of some incident tile must be at most the observed magnitude
plus the specified error. This one-sided comparison also works after smoothing. -/
def SectionBound (t : Fin n → UnitSquare) (L : ℝ) (X : ℝ → Point) (b : ℝ)
    (w : Point → ℝ) : Prop :=
  ∀ v : ℝ → ℝ, IntegrableOn (fun x => v x ^ 2) (Icc 0 L) →
    (∀ x ∈ Icc 0 L, ∃ i, X x ∈ (t i).closedTile ∧ (t i).inclination ≤ |v x| + w (X x)) →
    b ≤ ∫ x in Icc 0 L, v x ^ 2

theorem SectionBound.read {X : ℝ → Point} {b : ℝ} (h : SectionBound t L X b 0)
    {v : ℝ → ℝ} (r : Reads t L X v) : b ≤ ∫ x in Icc 0 L, v x ^ 2 := by
  apply h v r.integrable
  intro x hx
  obtain ⟨i, hi, e⟩ := r.2 x hx
  exact ⟨i, hi, by simp [e]⟩

/-- Outside a set of relative length at most ε, both sections with that
coordinate have energy at least (2 - ε) times the gap to the next integer. -/
def Straight (t : Fin n → UnitSquare) (L ε : ℝ) (w : Point → ℝ := 0) : Prop :=
  ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≠ ⊤ ∧ volume.real B ≤ ε * L ∧
    ∀ y ∈ Icc 0 L, y ∉ B →
      SectionBound t L (fun x => (x, y)) ((2 - ε) * (⌈L⌉₊ - L)) w ∧
      SectionBound t L (fun x => (y, x)) ((2 - ε) * (⌈L⌉₊ - L)) w

private theorem transpose (c : Covers t (rect L L)) :
    Covers (fun i => (t i).swapAxes) (rect L L) := by
  intro p hp
  obtain ⟨i, hi⟩ := c p.swap ⟨hp.2, hp.1⟩
  exact ⟨i, by rw [UnitSquare.closedTile_swapAxes]; exact hi⟩

theorem SectionBound.transpose {y b : ℝ} {w : Point → ℝ}
    (h : SectionBound (fun i => (t i).swapAxes) L (fun x => (x, y)) b (w ∘ Prod.swap)) :
    SectionBound t L (fun x => (y, x)) b w := by
  intro v iv r
  apply h v iv
  intro x hx
  obtain ⟨i, hi, e⟩ := r x hx
  refine ⟨i, by rw [UnitSquare.closedTile_swapAxes]; exact hi, ?_⟩
  have same : (t i).swapAxes.inclination = (t i).inclination := by
    rw [UnitSquare.inclination_eq_orientationDist, UnitSquare.inclination_eq_orientationDist]
    simp [orientationDist, orientation, UnitSquare.swapAxes]
  exact same.le.trans e

/-- Finite criterion. The size parameter A pays for both the excess and the
local angular control. There is no bound on the number of orientations. -/
theorem straight_criterion :
    ∃ K ≥ (1 : ℝ), ∀ {L δ q A ε : ℝ}, 1 ≤ L → δ = ⌈L⌉₊ - L → 0 < q → q ≤ 1 →
      100 * q ≤ ε → 1 ≤ A → A ≤ q ^ 3 * δ * L → 8 * A ^ 3 ≤ q ^ 5 * δ * L ^ 2 →
      ∀ {n : ℕ} {t : Fin n → UnitSquare}, Covers t (rect L L) →
        ∀ {w : Point → ℝ}, (∀ p, 0 ≤ w p) → Integrable w →
          K * (n - L ^ 2) + (∫ p, w p) ≤ A → Straight t L ε w := by
  obtain ⟨K, hk, supply⟩ := exists_control
  refine ⟨K + 1, by linarith, fun {L δ q A ε} hl de hq small eps large lin cub
    {n t} c {w} hw iw pay => ?_⟩
  have hp := zero_lt_one.trans_le hl
  have hd : 0 ≤ δ := de.symm ▸ sub_nonneg.mpr (Nat.le_ceil _)
  have one : δ ≤ 1 := by linarith only [de, Nat.ceil_lt_add_one hp.le]
  have pos : 0 ≤ (n : ℝ) - L ^ 2 := by
    simpa [sq, sub_nonneg] using c.area_le_card hp.le hp.le
  have cost : (n : ℝ) - L ^ 2 ≤ A := by
    have z : 0 ≤ ∫ p, w p := integral_nonneg hw
    linarith only [pay, mul_nonneg hk.le pos, z]
  have rows (s : Fin n → UnitSquare) (cov : Covers s (rect L L))
      (u : Point → ℝ) (hu : ∀ p, 0 ≤ u p) (iu : Integrable u) (eq : (∫ p, u p) = ∫ p, w p) :
      ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≠ ⊤ ∧ volume.real B ≤ 50 * q * L ∧
        ∀ y ∈ Icc 0 L, y ∉ B → SectionBound s L (fun x => (x, y)) ((2 - ε) * δ) u := by
    obtain ⟨f, h, b⟩ := supply hp.le cov
    have h' : Control s L (f + u) :=
      ⟨fun p => add_nonneg (h.nonneg p) (hu p), h.integrable.add iu,
        fun {_ _ _ _ _} hx hy a b =>
          (h.compare hx hy a b).trans (le_add_of_nonneg_right (hu _))⟩
    have total : (∫ p, (f + u) p) ≤ A := by
      simp only [Pi.add_apply, integral_add h.integrable iu]
      linarith only [b, pay, pos, eq]
    obtain ⟨B, m, fin, size, ok⟩ := row_scale h' cov hl de hq small large cost total lin cub
    refine ⟨B, m, fin, size, fun y hy keep v iv r => ?_⟩
    obtain ⟨fi, low, tilt, price⟩ := ok y hy keep
    exact (mul_le_mul_of_nonneg_right (by linarith only [hq, eps]) hd).trans
      (row_energy hu h cov hp.le hq hd one fi low tilt price iv r)
  obtain ⟨B, mb, fb, b, hb⟩ := rows t c w hw iw rfl
  have iw' : Integrable w ((volume : Measure ℝ).prod volume) := iw
  obtain ⟨D, md, fd, d, hd'⟩ := rows _ (transpose c) (w ∘ Prod.swap) (fun _ => hw _) iw'.swap
    (integral_prod_swap (μ := volume) (ν := volume) w)
  refine ⟨B ∪ D, mb.union md, (measure_union_lt_top fb.lt_top fd.lt_top).ne, ?_, ?_⟩
  · linarith only [measureReal_union_le (μ := volume) B D, b, d,
      mul_le_mul_of_nonneg_right eps hp.le]
  intro y hy keep
  rw [← de]
  exact ⟨hb y hy (fun h => keep (Or.inl h)),
    (hd' y hy (fun h => keep (Or.inr h))).transpose⟩

end SquarePacking.SquareCovering.Sharp
