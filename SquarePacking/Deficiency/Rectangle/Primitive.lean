module

public import SquarePacking.Deficiency.Rectangle.Fields
public import SquarePacking.Deficiency.LocalEstimates
import Mathlib.Tactic.Linarith

/-! # Both vertical primitives at the physical walls

The top row of the extension can be arbitrarily far from the observation
height. The field is zero throughout the added rows beyond k + 1.
-/

public section

open Set MeasureTheory
open scoped ENNReal Interval
open SquarePacking.WastedSpace.SharpWaste SquarePacking.WastedSpace.SharpWaste.Spans

namespace SquarePacking.Deficiency.Rectangle

open LocalEstimates

variable {n k m r : ℕ}

/-- Both phases agree on the closed original board, including gaps and seams. -/
theorem SquareExtension.phase {P : Packing (Fin m) n k} {Q : Packing (Fin r) n n}
    (ext : SquareExtension P Q) (le : k ≤ n) (d : TransportDirection) {x t : ℝ}
    (h : d.physical (x, t) ∈ rect n k) :
    phaseSection Q.pinwheelCompletion d t x = phaseSection P.pinwheelCompletion d t x := by
  let z := d.physical (x, t)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hk := Nat.cast_nonneg (α := ℝ) k
  by_cases hit : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := hit
    obtain ⟨j, eq⟩ := ext.original i
    have h₁ : (x, t) ∈ (d.sectionTile (P.tile i)).openTile := by
      rw [d.openTile_sectionTile]; exact hi
    have h₂ : (x, t) ∈ (d.sectionTile (Q.tile j)).openTile := eq.symm ▸ h₁
    unfold phaseSection
    rw [axialPhase_interior (sections_disjoint (Q.pinwheelCompletion_disjoint hn hn) d)
          (i := Sum.inl j) h₂,
        axialPhase_interior (sections_disjoint (P.pinwheelCompletion_disjoint hn hk) d)
          (i := Sum.inl i) h₁]
    change (d.sectionTile (Q.tile j)).verticalPhase _ = (d.sectionTile (P.tile i)).verticalPhase _
    rw [eq]
  have gap {a l : ℕ} (R : Packing (Fin l) n a) (ha : k ≤ a)
      (miss : ∀ i, z ∉ (R.tile i).openTile) :
      phaseSection R.pinwheelCompletion d t x = gridPhase t := by
    have member (i) : (x, t) ∉ (d.sectionTile (R.pinwheelCompletion i)).openTile := by
      rw [d.openTile_sectionTile]
      cases i with
      | inl i => exact miss i
      | inr j =>
        have hz : z ∈ rect n a := ⟨h.1, h.2.1, h.2.2.trans (Nat.cast_le.mpr ha)⟩
        exact fun he => disjoint_left.mp (j.1.openTile_disjoint_rect n a j.2) he hz
    simp [phaseSection, axialPhase, tileForward, indicator_of_notMem, member]
  rw [gap P le_rfl (not_exists.mp hit)]
  apply gap Q le
  intro j hj
  rcases ext.tiles j with ⟨i, eq⟩ | extra
  · exact hit ⟨i, eq ▸ hj⟩
  exact (not_lt.mpr h.2.2) (extra.2 z hj)

private theorem top_primitive (P : Packing (Fin m) n k) (le : k ≤ n)
    {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (x t : ℝ) :
    let g := magnitude P.pinwheelCompletion δ .vertical
    primitive g x t (n + 5) = primitive g x t (k + 5) := by
  intro g
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hk := Nat.cast_nonneg (α := ℝ) k
  let f := fun y => g (x, y) ^ 2 / 2
  have cf : Continuous f :=
    (((field_regular (P.pinwheelCompletion_disjoint hn hk) hp hs).1.norm.comp
      (continuous_const.prodMk continuous_id')).pow 2).div_const _
  have zero : (∫ y in (k : ℝ) + 5..(n : ℝ) + 5, f y) = 0 := by
    have eq : EqOn f (fun _ => 0) (uIcc ((k : ℝ) + 5) ((n : ℝ) + 5)) := by
      intro y hy
      rw [uIcc_of_le (add_le_add_left (Nat.cast_le.mpr le) _)] at hy
      have hz := (outside_fields P hn hk hp hs (y := y) (.inr (by linarith [hy.1])) x).1
      change ‖capField P.pinwheelCompletion δ (x, y)‖ ^ 2 / 2 = 0
      simp [hz]
    rw [intervalIntegral.integral_congr eq]
    simp
  have add := intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable t ((k : ℝ) + 5) (μ := volume))
    (cf.intervalIntegrable _ ((n : ℝ) + 5))
  rw [zero, add_zero] at add
  exact add.symm

/-- Each section has a single exceptional set for the two signs and endpoints. -/
theorem vertical_primitives :
    ∃ C > (0 : ℝ), ∀ {n k m : ℕ} {δ E ε : ℝ} (P : Packing (Fin m) n k), k ≤ n →
      P.waste ≤ E → 1 ≤ E → 1 / Real.sqrt E ≤ δ / 2 → δ ≤ slopeCutoffAngle → 0 < ε →
      let tile := P.pinwheelCompletion
      let g := magnitude tile δ .vertical
      ∀ t ∈ Icc (0 : ℝ) k, ∃ U : Set ℝ, MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (C * E * Real.sqrt E / ε) ∧
        ∀ x ∈ Icc (0 : ℝ) n, x ∉ U → ∀ θ, gridPhase θ = phaseSection tile .vertical t x →
          integerDistance (θ + primitive g x (-5) t) ≤ ε ∧
          integerDistance (θ - primitive g x t (k + 5)) ≤ ε := by
  obtain ⟨C, pc, phases⟩ := two_wall_phases
  refine ⟨C, pc, ?_⟩
  intro n k m δ E ε P le he large cut hs pe tile g t ht
  have hp : 0 < δ := by
    have hE := zero_lt_one.trans_le large
    linarith [show 0 < 1 / Real.sqrt E by positivity]
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨r, Q, ext⟩ := square_extension P le
  obtain ⟨U, mu, cost, ok⟩ := phases Q (ext.waste.le.trans he) large cut hs pe .vertical t
    ⟨ht.1, ht.2.trans (Nat.cast_le.mpr le)⟩
  refine ⟨U, mu, cost, ?_⟩
  intro x hx out θ hθ
  have eq := ext.phase le .vertical (x := x) (t := t) ⟨hx, ht⟩
  have pred := ok x hx out θ (hθ.trans eq.symm)
  have same : magnitude Q.pinwheelCompletion δ .vertical = g := by
    unfold g tile magnitude
    rw [(ext.fields hp cap).1]
  rw [same, top_primitive P le hp cap x t] at pred
  exact pred

end SquarePacking.Deficiency.Rectangle
