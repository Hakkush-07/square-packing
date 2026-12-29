module

public import SquarePacking.Deficiency.PhysicalWindows.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Using the common area bound only on the active short steps -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι β : Type} [Fintype β] {tile : ι → UnitSquare} {δ : ℝ}

open Classical in
def kept (S : β → Tube tile δ) (b M N cap : ℝ) :=
  Finset.univ.filter fun i => active (S i) b M N cap (reference (S i))

variable {S : β → Tube tile δ} {U H b ξ V N M cap k C e p B : ℝ}

theorem mem_kept {i : β} : i ∈ kept S b M N cap ↔ active (S i) b M N cap (reference (S i)) := by
  classical
  simp [kept]

def fee (p k N B M : ℝ) := 2 * p + k / N + B / M

theorem fee_nn (pp : 0 < p) (pk : 0 < k) (pn : 0 < N) (pb : 0 < B) (pm : 0 < M) :
    0 ≤ fee p k N B M := by unfold fee; positivity

theorem recovery (pc : 0 < C) (pn : 0 < N) (pm : 0 < M) (px : 0 < ξ)
    (pk : 0 < k) (pp : 0 < p) (pb : 0 < B)
    (hc : 0 ≤ cap) (bound : cap * U ≤ k * b)
    (g : ∀ i, Shape (S i) U H b ξ V N C e)
    (pen : ∀ i, distance (S i).M (penalty (S i) M) (S i).l (S i).r ≤
      ENNReal.ofReal (B / M * (S i).budget))
    (err : ∀ i ∈ kept S b M N cap,
      (S i).M * |reference (S i) (S i).r - reference (S i) (S i).l| ≤ p * (S i).budget) :
    (∑ i, charge (S i) M cap) +
      (∑ i, distance (S i).M (penalty (S i) M) (S i).l (S i).r) ≤
    (∑ i ∈ kept S b M N cap, jump (S i) cap (frozen (S i)) (penalty (S i) M)) +
      ENNReal.ofReal (fee p k N B M * ∑ i, (S i).budget) := by
  classical
  have nn (i) := budget_nn (S i) ((g i).anchor.1.trans (g i).anchor.2)
  have eq : (∑ i ∈ kept S b M N cap, jump (S i) cap (frozen (S i)) (penalty (S i) M)) =
      ∑ i, if i ∈ kept S b M N cap then jump (S i) cap (frozen (S i)) (penalty (S i) M)
        else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [eq, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (fee_nn pp pk pn pb pm) (nn i)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have nb := nn i
  unfold fee
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
  apply add_le_add _ (pen i)
  split_ifs with hi
  · obtain ⟨_, W, _⟩ := (g i).weight
    apply (restore W.pos pp nb (err i hi)).trans
    rw [add_mul]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
  rw [zero_add, add_mul]
  exact (discard (g i) pc pn pm px pk hc bound (mt mem_kept.mpr hi)).trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity)))

theorem cancel_cost {X Y A R F E D : ℝ≥0∞} (finite : R ≠ ⊤)
    (base : X + Y ≤ A + (E + R)) (back : F + R ≤ Y + D) :
    X + F ≤ A + E + D := by
  apply (ENNReal.add_le_add_iff_right finite).mp
  calc
    X + F + R = X + (F + R) := add_assoc ..
    _ ≤ X + (Y + D) := add_le_add le_rfl back
    _ = X + Y + D := (add_assoc ..).symm
    _ ≤ A + (E + R) + D := add_le_add base le_rfl
    _ = _ := by ac_rfl

end SquarePacking.Deficiency.PhysicalWindows
