module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Leaf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding a second good path on high material
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {z : Point} {p b μ : ℝ}

/-- A high tile cannot be a point of agreement on both families of
paths. In particular it is enough to remove one fixed set of entering
labels in the transverse direction, along with the two area errors. -/
theorem Agreement.no_crossing (a : Agreement f R j p b μ z p)
    (c : Agreement f R (!j) p b μ z.swap p) : False := by
  have one := a.2.1
  have zero := c.2.2.1
  simp only [ite_true] at one
  exact zero_ne_one (zero.symm.trans one)

/-- For b ≥ q e and waste at most H E, the extra loss of entire
cells in leaf_agreement is at most ε R once ξ is small relative to
q. The constants G and Z may be fixed after that choice. -/
theorem label_scale {H q ε ξ : ℝ} (pq : 0 < q) (pe : 0 < ε)
    (nf : 0 ≤ ξ) (fine : 48 * ξ * ((diskArea 200).toReal * H) ≤ ε * q)
    (G Z : ℝ) (ng : 0 ≤ G) (nz : 0 ≤ Z) :
    ∀ᶠ x : ℝ in atTop, ∀ b w : ℝ, q / x ^ 6 ≤ b → 0 ≤ w → w ≤ H * x ^ 18 →
      ENNReal.ofReal (G * x ^ 23) + ENNReal.ofReal (Z * x ^ 23) +
        ENNReal.ofReal (24 * ξ * ((diskArea 200).toReal * w) / b) ≤
        ENNReal.ofReal (ε * x ^ 24) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * (G + Z) / ε)]
    with x px large
  intro b w lo nw small
  have pb : 0 < b := lt_of_lt_of_le (by positivity) lo
  have nd : 0 ≤ (diskArea 200).toReal := ENNReal.toReal_nonneg
  have cost : 24 * ξ * ((diskArea 200).toReal * w) / b ≤ ε * x ^ 24 / 2 := by
    rw [div_le_iff₀ pb]
    calc
      _ ≤ 24 * ξ * ((diskArea 200).toReal * (H * x ^ 18)) := by gcongr
      _ ≤ ε * x ^ 24 / 2 * (q / x ^ 6) := by
        field_simp
        linarith only [fine]
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [cost,mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).mp large)
    (show 0 ≤ x ^ 23 by positivity)]

end SquarePacking.WastedSpace.SharpWaste.Gap
