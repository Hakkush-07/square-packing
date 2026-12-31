module

public import SquarePacking.SquareCovering.Sharp.VisibleOverlap
public import SquarePacking.SquareCovering.Sharp.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A jump comparison on the actual owner field of the covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ e M x y : ℝ}
    {d : TransportDirection} {p : Point} {i j : BoardIndex n} {α : Type*}
    {W : Windows α} {G : Family (complete t L) η}
variable {a b u U : ℝ}

def ownerLine (t : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection)
    (p : Point) (x : ℝ) :=
  ∫ y in side p.2, rate d p (x, y) * raw t L (signedCap δ) (d.physical (x, y))

theorem owner_line_error (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (hp : 0 ≤ δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (hc : u ∈ side p.2) (nh : 0 ≤ η) (ne : 0 ≤ e) (nu : 0 ≤ U)
    (model : ∀ y, |y - p.2| ≤ 1 / 100 → ∀ i, d.physical (x, y) ∈ (complete t L i).closedTile →
      |signedCap δ (complete t L i) - jumpStep u a b y| ≤ U + spill u η e y) :
    |ownerLine t L δ d p x| ≤ |b - a| * kernel d p x u + M * (U + 2 * η * e) := by
  let f := fun y => rate d p (x, y) * raw t L (signedCap δ) (d.physical (x, y))
  let g := fun y => rate d p (x, y) * jumpStep u a b y
  let h := fun y => U + spill u η e y
  have fi : IntegrableOn f (side p.2) :=
    ((rate_cont d p).comp (continuous_const.prodMk continuous_id')).integrableOn_Icc.mul_bdd
      ((raw_measurable t L _).comp
        (d.physical.continuous.measurable.comp
          (measurable_const.prodMk measurable_id'))).aestronglyMeasurable
      (Eventually.of_forall fun _ => abs_signedCap_le hp _)
  obtain ⟨gi, ge⟩ := step_int d p x hc a b
  have ui : IntegrableOn (fun _ => U) (side p.2) := integrableOn_const measure_Icc_lt_top.ne
  obtain ⟨si, bound⟩ := spill_cost ne nh u (side p.2)
  have hi : IntegrableOn h (side p.2) := ui.add si.integrableOn
  have cmp (y) : |f y - g y| ≤ M * h y := by
    unfold f g
    rw [← mul_sub, abs_mul]
    by_cases z : rate d p (x, y) = 0
    · rw [z, abs_zero, zero_mul]
      exact mul_nonneg nm (add_nonneg nu (spill_nn ne _ _ _))
    apply mul_le_mul (bd ..) _ (abs_nonneg _) nm
    have near : |y - p.2| ≤ 1 / 100 := by
      rw [abs_sub_comm]
      exact (rate_near z).2.trans (by norm_num)
    obtain ⟨i,m,ang⟩ := c.label hl (d.physical (x,y))
    unfold raw representative
    rw [← ang]
    exact model y near i m
  have dist := (abs_integral_le_integral_abs (f := fun y => f y - g y)
    (μ := volume.restrict (side p.2))).trans
    (integral_mono (fi.sub gi).abs (hi.const_mul M) cmp)
  rw [integral_sub fi gi, integral_const_mul] at dist
  have hh : (∫ y in side p.2, h y) ≤ U + 2 * η * e := by
    unfold h
    rw [integral_add ui si.integrableOn, setIntegral_const, smul_eq_mul,
      side, length_side _ (by norm_num)]
    exact add_le_add (by linarith only [nu]) bound
  have r := (abs_add_le (∫ y in side p.2, g y)
    ((∫ y in side p.2, f y) - ∫ y in side p.2, g y)).trans
      (add_le_add ge.le (dist.trans (mul_le_mul_of_nonneg_left hh nm)))
  rw [add_sub_cancel] at r
  exact r

theorem owner_line_bound (c : Covers t (rect L L)) (hl : 0 ≤ L) (A : Accuracy τ ρ η κ)
    (hp : 0 ≤ δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (S : Active W (complete t L) d p ρ η) (q : Quiet t L d p η)
    (full : LongContacts W G ρ) (hx : x ∈ side p.1) (ne : 0 ≤ e) (nu : 0 ≤ U)
    (osc : ∀ i, meetLine t L d p x i → ∀ j, meetLine t L d p x j →
      |signedCap δ (complete t L j) - signedCap δ (complete t L i)| ≤ e)
    (edges : e ≤ U ∨ ∀ i, meetLine t L d p x i →
      |x - transverse (complete t L) d 1 i| ≤ 1 / 2 - ρ) :
    |ownerLine t L δ d p x| ≤ G.lines δ d p x + M * (U + 2 * η * e) := by
  let tile := complete t L
  have single (cmp : ∀ i, meetLine t L d p x i → ∀ j, meetLine t L d p x j →
      |signedCap δ (tile j) - signedCap δ (tile i)| ≤ U) :
      |ownerLine t L δ d p x| ≤ G.lines δ d p x + M * (U + 2 * η * e) := by
    obtain ⟨i,hi⟩ := completed_cover c hl (d.physical (x,p.2))
    have m : meetLine t L d p x i := ⟨p.2, by norm_num, hi⟩
    have h := owner_line_error (x := x) (d := d) (a := signedCap δ (tile i))
      (b := signedCap δ (tile i)) c hl hp nm bd
      (show p.2 ∈ side p.2 from ⟨by linarith, by linarith⟩) A.trim.le ne nu
      (fun y hy j hit => by
        rw [jumpStep, ite_self]
        exact (cmp i m j ⟨y,hy,hit⟩).trans (le_add_of_nonneg_right (spill_nn ne ..)))
    simp only [sub_self, abs_zero, zero_mul, zero_add] at h
    exact h.trans (le_add_of_nonneg_left (G.lines_nn ..))
  rcases edges with bad | core
  · exact single fun i hi j hj => (osc i hi j hj).trans bad
  have sm : η ≤ 1 / 100 := by linarith [A.bounds.1,A.small,A.narrow]
  let N : InsideLine t L d p ρ η x := ⟨A.trim,sm,A.bounds.1,hl,hx,q,core⟩
  rcases N.alternatives with one | ⟨i,j,hi,hj,lt⟩
  · exact single fun i hi j hj => by rw [one i hi j hj,sub_self,abs_zero]; exact nu
  obtain ⟨pitch,near,only⟩ := N.ordered hi hj lt
  have mem : topLevel tile d i ∈ side p.2 := by
    unfold topLevel tile
    constructor <;> linarith [abs_le.mp near]
  have edge : x ∈ edgeInterval tile d i := by
    unfold edgeInterval band tile
    constructor <;> linarith [abs_le.mp (N.core i hi), A.split]
  apply le_trans _ (add_le_add (Family.pays (N.key c A S full hi hj lt) edge) le_rfl)
  apply owner_line_error c hl hp nm bd mem A.trim.le ne nu
  intro y hy k hk
  have m : meetLine t L d p x k := ⟨y,hy,hk⟩
  have v := (cover_extent (m.tilt hx q) hk).2
  rw [level_center] at v
  apply le_trans _ (le_add_of_nonneg_left nu)
  have nn := spill_nn ne (topLevel tile d i) η y
  have pe := A.trim
  have sw := osc i hi j hj
  unfold jumpStep
  rcases only k m with rfl | rfl
  · split
    · simpa using nn
    · rw [abs_sub_comm, spill, indicator_of_mem]
      · exact sw
      unfold topLevel at *
      constructor <;> linarith [abs_le.mp v]
  split
  · rw [spill, indicator_of_mem]
    · exact sw
    unfold topLevel at *
    constructor <;> linarith [abs_le.mp v]
  simpa using nn

end SquarePacking.SquareCovering.Sharp
