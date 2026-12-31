module

public import SquarePacking.SquareCovering.Sharp.UnusedExcess
public import SquarePacking.WastedSpace.SharpWaste.Charging.Assigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both directions and both kinds of contact in one finite excess estimate -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ : ℝ}
    {F G : Family (complete t L) η} {α : Type*}
variable {β γ : Type*}

/-- The section tiles and physical midpoints agree with the assigned keys.
Their negative packing areas are the areas of the double intersections. -/
theorem matched_overlap (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (f : PrivateStrips F) {I : Finset β} {D : β → Piece γ η ρ κ}
    (fit : Matched I D F) : (∑ i ∈ I, (D i).rows.area) ≤ overlapArea F := by
  classical
  obtain ⟨K, once, fit⟩ := fit
  have nn := fun {k} hk => f.nonneg_key (k := k) (completed_cover c hl) hk
  rw [slot_sum, overlapArea, Family.total, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum_of_injOn K once
  · exact Finset.image_subset_iff.mpr (fun x hx => (fit x hx).1)
  · intro x hx
    obtain ⟨hk, lo, hi, mid, width⟩ := fit x hx
    rw [mul_left_comm, ← lo, ← hi, ← mid, ← width]
    have h : -(D x.1).rows.sign ≤ 1 :=
      (neg_le_abs _).trans_eq (D x.1).rows.unit
    simpa only [neg_mul_neg, Contact.area] using mul_le_of_le_one_left (nn hk) h
  exact fun _ hk _ => nn hk

/-- The jump estimate uses only the remainder after the slab charge.
In particular the coefficient does not double when both axes occur. -/
theorem finite_overlap (c : Covers t (rect L L)) (hl : 0 ≤ L) (W : Windows α)
    (f : PrivateStrips F) (g : PrivateStrips G)
    (slabs : ∀ k ∈ F.keys, ∃ i u, SlabUse W (complete t L) k i u)
    (smooth : ∀ k ∈ G.keys, SmoothUse W (complete t L) k)
    (I : Finset β) (D : β → Piece γ η ρ κ) (fit : Matched I D F)
    (A : Accuracy τ ρ η κ) (δ : ℝ) (long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k) :
    (∑ i ∈ I, (D i).variation) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * (n - L ^ 2 : ℝ)) := by
  obtain ⟨trim, sk, pu, _, loss, factor_le⟩ := A.bounds
  have nt := A.pos
  have nk := A.relative
  have ne := A.trim
  have nr := A.split
  have nf : 0 ≤ factor η ρ κ := by unfold factor; positivity
  have slab := (slab_sum I D ne.le nr trim nk sk).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (matched_overlap c hl f fit) nf))
  have sum := unused_jump c hl W f g slabs smooth pu long δ
  rw [G.two_directions] at sum
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have na := f.nonneg (completed_cover c hl)
  have gain : 2 ≤ (2 + τ) * (1 - ρ - 4 * η) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left loss (by positivity : 0 ≤ 2 + τ),
      mul_le_of_le_one_right nt.le A.small, nt]
  apply (add_le_add slab le_rfl).trans
  rw [← ENNReal.ofReal_add (mul_nonneg nf na) nj]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right gain nj, mul_le_mul_of_nonneg_left sum
    (by positivity : 0 ≤ 2 + τ), mul_le_mul_of_nonneg_right (factor_le.trans
      (by linarith : 2 + τ / 2 ≤ 2 + τ)) na]

end SquarePacking.SquareCovering.Sharp
