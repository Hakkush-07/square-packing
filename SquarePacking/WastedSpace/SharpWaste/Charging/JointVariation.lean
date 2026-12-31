module

public import SquarePacking.WastedSpace.SharpWaste.Charging.JointCharge
public import SquarePacking.WastedSpace.SharpWaste.Charging.SlabSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single finite bound for slab variation and long jumps

The assignment identifies each side of a lower tile with its
physical gap. The bound charges both directions at once.
Estimating the smoothed derivative by these jumps is separate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι α β γ : Type*} {tile : ι → UnitSquare} {η ρ κ : ℝ}

/-- Matching includes the actual section tiles and the interval in
their coordinates. Distinct slots must have distinct contact keys. -/
def Matched (S : Finset β) (D : β → Piece α η ρ κ) (F : Family tile η) :=
  ∃ K : (Σ _ : β, α × Bool) → Contact ι, Set.InjOn K (slots S D) ∧
    ∀ x ∈ slots S D, K x ∈ F.keys ∧
      (K x).low tile = ((D x.1).rows.tiles x.2.1).base ∧
      (K x).high tile = (D x.1).neighbor x.2 ∧
      F.mid (K x) = (D x.1).mid x.2 ∧ F.width (K x) = (D x.1).width x.2

theorem Matched.total {S : Finset β} {D : β → Piece α η ρ κ} {F : Family tile η}
    (h : Matched S D F) (hd : Pairwise fun i j =>
      Disjoint (tile i).openTile (tile j).openTile) :
    (∑ i ∈ S, (D i).rows.area) ≤ F.total := by
  classical
  obtain ⟨K, once, fit⟩ := h
  rw [slot_sum, Family.total]
  apply Finset.sum_le_sum_of_injOn K once
  · exact Finset.image_subset_iff.mpr (fun x hx => (fit x hx).1)
  · intro x hx
    obtain ⟨_, lo, hi, mid, width⟩ := fit x hx
    have pos := (F.valid _ (fit x hx).1).nonneg hd
    rw [mul_left_comm, ← lo, ← hi, ← mid, ← width]
    exact mul_le_of_le_one_left pos ((le_abs_self _).trans_eq (D x.1).rows.unit)
  exact fun k hk _ => (F.valid k hk).nonneg hd

theorem joint_variation {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (W : Windows γ) (F G : Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ F.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (S : Finset β) (D : β → Piece α η ρ κ) (fit : Matched S D F)
    (ne : 0 ≤ η) (pr : 0 < ρ) (small : 8 * η ≤ ρ) (nk : 0 ≤ κ) (sk : κ ≤ 2)
    (δ : ℝ) {u : ℝ} (pu : 0 ≤ u) (long : ∀ k ∈ G.keys, u ≤ G.width k) :
    (∑ i ∈ S, (D i).variation) + ENNReal.ofReal (u ^ 2 * G.jumps δ) ≤
      ENNReal.ofReal (factor η ρ κ * P.waste) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cj := joint_charge P hl W F G slabs smooth δ pu long
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have jump : 0 ≤ u ^ 2 * G.jumps δ := by positivity
  have nf : 2 ≤ factor η ρ κ := by
    unfold factor
    apply le_trans (by linarith : 2 ≤ 2 + κ)
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have low : 0 ≤ factor η ρ κ := by linarith
  have slack := mul_le_mul_of_nonneg_left (show F.total ≤ P.waste by linarith only [cj, jump])
    (sub_nonneg.mpr nf)
  have bound := (slab_sum S D ne pr small nk sk).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (fit.total hd) low))
  apply (add_le_add bound le_rfl).trans
  rw [← ENNReal.ofReal_add (mul_nonneg low (F.nonneg hd)) jump]
  exact ENNReal.ofReal_le_ofReal (by linarith only [slack, cj])

end SquarePacking.WastedSpace.SharpWaste.Charging
