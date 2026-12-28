module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TestLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive fraction survives the margin and label tests -/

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

/-- The loss has two sources, one per retained block and one on the
whole board. Pay for the latter only once on the coarse chain. -/
theorem test_total {m w pad price : ℝ}
    (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x)
    (nt : 0 ≤ τ) (np : 0 ≤ pad) (nw : 0 ≤ w) (nm : 0 ≤ m)
    (ne : 0 ≤ price)
    (edges :
      let C := Msh.nodes.coarse
      ∀ q ∈ Icc 0 L, (∑ k ∈ Finset.range C.m, edge (f false).flow (velocity a x) pad
        (Msh.labelsAt (C.node k)) (Msh.labelsAt (C.node (k + 1))) q) ≤ price)
    (flux : (∫⁻ z, lineFlux (returnVelocity P δ) z) ≤ ENNReal.ofReal price)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    (∑ i ∈ I, volume (Msh.blockRun i g \ Msh.blockRun i 0)) ≤
      (∑ i ∈ I, volume (Msh.testStarts pad m w i)) +
        ENNReal.ofReal (7 * price + I.card * (14 * w + 8 * m + 4 * (τ * x ^ 12))) := by
  let E := fun i => edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + g))
  let r := 14 * w + 8 * m + 4 * (τ * x ^ 12)
  have nr : 0 ≤ r := by unfold r; positivity
  have bound (q) (hq : q ∈ Icc 0 L) : (∑ i ∈ I, E i q) ≤ price :=
    Msh.whole_edges sub na np q (edges q hq)
  have localCost : (∑ i ∈ I, ENNReal.ofReal (2 * (E i 0 + E i L + E i y) + r)) ≤
      ENNReal.ofReal (6 * price + I.card * r) := by
    have pos (i q) : 0 ≤ E i q := by unfold E CoverGrid.edge height; positivity
    have nn (i : ℕ) (_ : i ∈ I) : 0 ≤ 2 * (E i 0 + E i L + E i y) + r :=
      add_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (pos _ _) (pos _ _)) (pos _ _))) nr
    rw [← ENNReal.ofReal_sum_of_nonneg nn,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hl := hy.1.trans hy.2
    linarith only [bound 0 ⟨le_rfl,hl⟩,bound L ⟨hl,le_rfl⟩,bound y hy]
  have cost := Finset.sum_le_sum (s := I) fun _ hi =>
    Msh.test_loss pair hy na small slow nt np nw nm (sub hi)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at cost
  apply cost.trans
  refine add_le_add le_rfl ((add_le_add localCost ((Msh.whole_flux pair sub).trans flux)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) ne]
  exact ENNReal.ofReal_le_ofReal (by unfold r; linarith)

private theorem test_scale {w N : ℝ} (px : 0 < x) (pa : 0 < a) (ps : 0 < S)
    (pb : 0 < b) (sb : b ≤ 1) (nn : 0 ≤ N)
    (window : w ≤ 2 * b ^ 2 * x ^ 12 / a) (time : τ ≤ b ^ 3 / a)
    (small : 65536 * (S + 1) * b ≤ S)
    (lower : S * (a * x ^ 12) / 2 ≤ b * N) (upper : b * N ≤ 2 * (S * (a * x ^ 12))) :
    S * x ^ 24 / 64 + (7 * (b ^ 3 * x ^ 24) +
      N * (14 * w + 8 * (50 * b ^ 2 * x ^ 12 / a) + 4 * (τ * x ^ 12))) ≤
        N * (b * x ^ 12 / (16 * a)) := by
  have count : S * x ^ 24 / 32 ≤ N * (b * x ^ 12 / (16 * a)) := by
    field_simp
    linarith only [lower]
  have cube : b ^ 3 ≤ b ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left sb (sq_nonneg b)]
  have aux : τ ≤ b ^ 2 / a := time.trans (div_le_div_of_nonneg_right cube pa.le)
  have per : 14 * w + 8 * (50 * b ^ 2 * x ^ 12 / a) + 4 * (τ * x ^ 12) ≤
      432 * b ^ 2 * x ^ 12 / a := by
    rw [div_eq_mul_inv] at window aux
    simp only [div_eq_mul_inv]
    linarith only [window,mul_le_mul_of_nonneg_right aux (by positivity : 0 ≤ x ^ 12)]
  have all : N * (432 * b ^ 2 * x ^ 12 / a) ≤ 864 * S * b * x ^ 24 := by
    field_simp
    linarith only [upper]
  have small' : 7 * b ^ 3 + 864 * S * b ≤ S / 64 := by
    linarith only [small,pow_le_of_le_one pb.le sb (by decide : 3 ≠ 0),
      mul_nonneg ps.le pb.le,pb]
  linarith only [count,mul_le_mul_of_nonneg_left per nn,all,
    mul_le_mul_of_nonneg_right small' (by positivity : 0 ≤ x ^ 24)]

/-- Uniform positive width on exactly the starts used in the phase test. -/
theorem tested_lower {w pad : ℝ} (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x)
    (time : τ ∈ Icc 0 (b ^ 3 / a)) (np : 0 ≤ pad) (nw : 0 ≤ w)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p) (angle : p ≤ π)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pk : 0 < stride) (pd : 0 < d)
    (len : b = g / (d : ℝ)) (pb : 0 < b) (sb : b ≤ 1)
    (window : w ≤ 2 * b ^ 2 * x ^ 12 / a) (tiny : 65536 * (S + 1) * b ≤ S)
    (edges :
      let C := Msh.nodes.coarse
      ∀ q ∈ Icc 0 L, (∑ k ∈ Finset.range C.m, edge (f false).flow (velocity a x) pad
        (Msh.labelsAt (C.node k)) (Msh.labelsAt (C.node (k + 1))) q) ≤ b ^ 3 * x ^ 24)
    (flux : (∫⁻ z, lineFlux (returnVelocity P δ) z) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24))
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) (growth : I ⊆ Msh.growth)
    (regular : ∀ i ∈ I, Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128))
    (lower : S * (a * x ^ 12) / 2 ≤ b * I.card)
    (upper : b * I.card ≤ 2 * (S * (a * x ^ 12))) :
    ENNReal.ofReal (S * x ^ 24 / 64) ≤
      ∑ i ∈ I, volume (Msh.testStarts pad (50 * b ^ 2 * x ^ 12 / a) w i) := by
  let m := 50 * b ^ 2 * x ^ 12 / a
  have nt := time.1
  have nm : 0 ≤ m := by unfold m; positivity
  have cost := Msh.test_total pair hy na small slow nt np nw nm (by positivity) edges flux sub
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top flux
  have fresh := Finset.sum_le_sum (s := I) fun i hi =>
    Msh.fresh_width pair px pa pp angle tilt pk pd len pb sb fin (sub hi) (growth hi)
      (regular i hi)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,
    nsmul_eq_mul] at fresh
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (7 * (b ^ 3 * x ^ 24) +
    I.card * (14 * w + 8 * m + 4 * (τ * x ^ 12)))) ENNReal.ofReal_ne_top).mp
  apply le_trans _ (fresh.trans cost)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (test_scale px pa ps pb sb (Nat.cast_nonneg I.card)
    window time.2 tiny lower upper)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
