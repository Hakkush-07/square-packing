module

public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.Deficiency.Basic

/-! # From wasted volume to the hypercube deletion threshold -/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.HypercubePacking

/-- A lower bound for waste passes to the first number of deletions permitting
compression, with exactly the same constant. -/
theorem deficiency_transfer_of_waste {d : ℕ} [NeZero d] {C : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → C * SquarePacking.minimumWaste x ≤ minimumWaste d x)
    {k : ℕ} (hk : 2 ≤ k) :
    C * ((SquarePacking.cStar k : ℝ) + 1) ≤ (cStar d k : ℝ) + 1 := by
  have hk₀ : 0 < k := by omega
  have hp := SquarePacking.tendsto_minimumWaste_left hk₀
  rw [SquarePacking.packingDeficiency_eq_cStar_add_one hk₀, Nat.cast_add, Nat.cast_one] at hp
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hp) (tendsto_minimumWaste_left_cStar hk₀)
  filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < k by exact_mod_cast hk)] with x hx
  exact h x hx.1.le

/-- One deletion and a waste comparison with constant `C` give the finite floor
bound with constant `C/2`, uniformly in the integer side. -/
theorem cStar_transfer_of_waste_and_one_deletion {d : ℕ} [NeZero d] {C : ℝ} (hC : 0 < C)
    (hw : ∀ x : ℝ, 1 ≤ x → C * SquarePacking.minimumWaste x ≤ minimumWaste d x)
    (hone : ∀ k : ℕ, 2 ≤ k → minimumSide d (k ^ d - 1) = k) {k : ℕ} (hk : 2 ≤ k) :
    1 + ⌊C / 2 * (SquarePacking.cStar k : ℝ)⌋₊ ≤ cStar d k := by
  have h₁ : 1 ≤ cStar d k :=
    (le_cStar_iff (by omega) (Nat.one_le_pow _ _ (by omega))).mpr (hone k hk)
  have hD := deficiency_transfer_of_waste hw hk
  have hlt : C / 2 * (SquarePacking.cStar k : ℝ) < cStar d k := by
    have : (1 : ℝ) ≤ cStar d k := by exact_mod_cast h₁
    linarith
  have hn₀ : 0 ≤ C / 2 * (SquarePacking.cStar k : ℝ) := by positivity
  have hf := (Nat.floor_le hn₀).trans_lt hlt
  have hn : ⌊C / 2 * (SquarePacking.cStar k : ℝ)⌋₊ < cStar d k := by exact_mod_cast hf
  omega

end SquarePacking.HypercubePacking
