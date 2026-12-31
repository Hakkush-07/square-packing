module

public import SquarePacking.SquareCovering.Sharp.Flat
public import SquarePacking.SquareCovering.Sharp.Centers
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # A controlled neighborhood of labels for moving and straight centers -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

def transportFactor := Classical.choose transport

theorem transportFactor_pos : 0 < transportFactor := (Classical.choose_spec transport).1

def windowLoss (E S B H : ℝ) := E / H + 2 * S * E / B

def FlatAt (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    (p : Point) (R A : ℝ) : Prop :=
  ∃ b : ℂ, (∫ q in box p R, ‖character t L d q - b‖) ≤ A

def windowCost (t : Fin n → UnitSquare) (L K R H B : ℝ) (p : Point) :=
  flatError (sourceFactor K) R H B + 2 * ∫ q in box p (R + 1), density t L 12 q

theorem neighborhoods (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (ph : 0 < H) (hh : H ≤ 1 / 16) (ps : 0 < S) (pr : 0 < R) (pb : 0 < B)
    (d : TransportDirection) :
    let E := transportFactor * (n - L ^ 2 : ℝ)
    let v := d.sectionVelocity (speed t L (1 / 4))
    ∃ s ≤ -R, ∃ (F : TransverseFlow v s) (D : ℝ → ℝ) (U : Set ℝ),
      TransportBound t L (1 / 4) H d F (L + R) D ∧ (∫ y, D y) ≤ E ∧
      MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (windowLoss E S B H) ∧
      ∀ x ∉ U, D x ≤ H ∧
        (Icc (x - S) (x + S) ⊆ Icc 0 L → ∀ u ∈ Icc 0 L, ∀ a,
          (∀ v ∈ Icc (u - R) (u + R), |F.position v x - a| + R + B ≤ S) →
          let p := d.physical (a, u)
          FlatAt t L d p R (windowCost t L K R H B p)) := by
  intro E v
  obtain ⟨s, hs, F, D, budget, entry, cost⟩ := entry_budget c hl opt (by norm_num) le_rfl ph
    (by linarith : H ≤ 1 / 4 / 4) d (-R) (L + R) (by linarith)
  obtain ⟨U, mu, size, good⟩ := select_neighborhoods budget.measurable budget.integrable
    budget.nonneg ps pb ph cost
  refine ⟨s, hs, F, D, U, budget, cost, mu, size, fun x hx => ⟨(good x hx).1, ?_⟩⟩
  intro inside u hu a travel p
  have times : Icc (u - R) (u + R) ⊆ Icc s (L + R) :=
    Icc_subset_Icc (by linarith [hu.1]) (by linarith [hu.2])
  obtain ⟨b, nb, flat⟩ := flat_box c hl hk h (by norm_num)
    (by linarith [Real.pi_gt_three]) ph (by unfold slopeCutoffAngle; linarith [Real.pi_gt_three])
    budget entry ps pr inside times (good x hx).2 travel
  exact ⟨b, (compare_box c hl opt d nb (a, u) R).trans (add_le_add flat le_rfl)⟩

theorem flow_quarter (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (h : Control t L (fun p => K * density t L 12 p)) (d : TransportDirection) :
    ContDiff ℝ 1 (d.sectionVelocity (speed t L (1 / 4))) :=
  (flow c hl h (by norm_num) (by linarith [Real.pi_gt_three]) d).1

def margins (L A : ℝ) := Icc 0 A ∪ Icc (L - A) L

theorem margins_size (L : ℝ) {A : ℝ} (ha : 0 ≤ A) :
    volume (margins L A) ≤ ENNReal.ofReal (2 * A) := by
  apply (measure_union_le ..).trans_eq
  rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
    ← ENNReal.ofReal_add ha ha, two_mul]

theorem inside_margins {x z A : ℝ} (hz : z ∈ Icc 0 L) (out : z ∉ margins L (S + A))
    (dist : |z - x| ≤ A) : Icc (x - S) (x + S) ⊆ Icc 0 L := by
  have lo : S + A < z := lt_of_not_ge fun le => out (Or.inl ⟨hz.1, le⟩)
  have hi : z < L - (S + A) := lt_of_not_ge fun le => out (Or.inr ⟨le, hz.2⟩)
  exact Icc_subset_Icc (by linarith [(abs_le.mp dist).2]) (by linarith [(abs_le.mp dist).1])

end SquarePacking.SquareCovering.Sharp
