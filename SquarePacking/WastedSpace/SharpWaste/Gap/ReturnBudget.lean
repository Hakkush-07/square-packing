module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnCore
public import SquarePacking.WastedSpace.SharpWaste.Gap.CorePrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The remaining initial readings on a sampled mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

variable {pad w radius err W β ζ : ℝ} {k' : ℕ}

/-- Charge ordinary returns to growth withdrawals. The budget also
covers trimming a fixed multiple of the block length at each reset
or missing strip, independently of the size of the jump. -/
theorem return_budget {H θ m M₀ : ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x H θ) (nh : 0 ≤ H) (st : θ ∈ Ioc 0 1)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p) (tilt : √(2 * a) / 2 ≤ p * x ^ 6)
    (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (half : 1 / (d : ℝ) ≤ 1 / 2) (nw : 0 ≤ w) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ζ) (flux : 24 * g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤
      ENNReal.ofReal (ζ * x ^ 24)) (cheap : 16 * (a + 1) * ζ ≤ b ^ 3)
    (nm : 0 ≤ m) (nM : 0 ≤ M₀) (margin : m ≤ M₀ * b * x ^ 12 / a) :
    let I := Msh.nodes.wholeStarts
    let R := Msh.returnValue β (b ^ 2) pad w
    let T := Msh.traceValue β (b ^ 2) m w
    (∑ i ∈ I, R i (i+g)) + (∑ i ∈ Msh.gaps, R i (i+1)) ≤
      ((∑ i ∈ I \ Msh.growth, T i (i+g)) + ∑ i ∈ Msh.gaps, T i (i+1)) +
      ENNReal.ofReal ((136 * S + 1 + (10 * S + 1 / a) * (4 + 4 * M₀)) * b ^ 3 * x ^ 24) := by
  intro I R T
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  obtain ⟨cost,jumps,_⟩ := Msh.mesh.estimates pb sb (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)
  have count : ((I ∩ Msh.growth).card : ℝ) * b ≤ 2 * a * S * x ^ 12 := by
    have sz : (I ∩ Msh.growth).card * g ≤ Msh.nodes.m :=
      (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)).trans
        Msh.nodes.whole_count
    have cnt : ((I ∩ Msh.growth).card : ℝ) * g ≤ Msh.nodes.m := by exact_mod_cast sz
    conv_lhs => rhs; rw [len]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [cnt,Msh.fine_count px pk pd]
  have few : ((I \ Msh.growth).card : ℝ) ≤ Msh.mesh.jumps.card :=
    Nat.cast_le.mpr (Msh.nodes.whole_resets (Finset.Subset.refl _) Msh.mesh.jumps)
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have grow := Msh.growth_withdrawals pair pg Finset.inter_subset_left
    (Finset.inter_subset_right (s₁ := I) (s₂ := Msh.growth))
  have small : p ≤ π := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have flow : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24) := by
    rw [mul_assoc] at flux
    have tiny : ζ ≤ b ^ 3 := by linarith only [cheap,ne,mul_nonneg pa.le ne]
    exact ((le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 24)).trans flux).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right tiny (by positivity)))
  have withdraw := withdrawal_scale pa px ps pb pp small tilt
    (grow.trans (add_le_add (ENNReal.ofReal_le_ofReal cost) le_rfl)) flow
  exact (Msh.return_split ready hl hs eq shape hy nw (sq_nonneg b) nm).trans
    (add_le_add le_rfl (core_price pa px ps pb sb nm nM margin nw window withdraw count
      (few.trans jumps) (thin.count px nh st)))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
