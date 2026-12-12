module

public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.CubePacking.Asymptotics.CountingBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Assembling lower bounds for the number of unit cubes

A region is specified by inequalities in physical coordinates. Counts are real
lower bounds so we can add them without rounding at internal cuts. Every bound
carries an actual finite family in the orthogonal-frame model. -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

abbrev Region := ℝ → ℝ → ℝ → Prop

def Box (X Y Z : ℝ) : Region := fun x y z =>
  0 ≤ x ∧ x ≤ X ∧ 0 ≤ y ∧ y ≤ Y ∧ 0 ≤ z ∧ z ≤ Z

def Fits (S : Region) (q : UnitCube 3) : Prop :=
  ∀ p ∈ q.closedTile, S (p 0) (p 1) (p 2)

/-- At least one edge is parallel to a coordinate axis. The pair of axes can vary by tile. -/
def Axial (q : UnitCube 3) : Prop := ∃ i j, |q.heightRow i j| = 1

/-- A lower bound witnessed by a finite packing of locally axial cubes. -/
def Fill (S : Region) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (q : ι → UnitCube 3), r ≤ Fintype.card ι ∧
    (∀ i, Fits S (q i)) ∧ (Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) ∧
      ∀ i, Axial (q i)

variable {S T V : Region} {a b : ℝ}

theorem Fill.empty (h : a ≤ 0) : Fill S a :=
  ⟨Empty, inferInstance, Empty.elim, by simpa using h,
    fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

theorem Fill.mono (h : Fill S a) (hab : b ≤ a) : Fill S b := by
  obtain ⟨ι, f, q, hr, hc, hd, ha⟩ := h
  exact ⟨ι, f, q, hab.trans hr, hc, hd, ha⟩

theorem Fill.sub (h : Fill S a) (hST : ∀ x y z, S x y z → T x y z) : Fill T a := by
  obtain ⟨ι, f, q, hr, hc, hd, ha⟩ := h
  exact ⟨ι, f, q, hr, fun i p hp => hST _ _ _ (hc i p hp), hd, ha⟩

theorem Fill.packing {L : ℝ} (h : Fill (Box L L L) a) :
    ∃ (n : ℕ) (P : Packing 3 (Fin n) L), P.LocallyAxial ∧ a ≤ n := by
  obtain ⟨ι, f, q, hr, hc, hd, ha⟩ := h
  let hp : Packing 3 ι L := ⟨q, by
    intro i p hi
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc i p hi
    constructor <;> intro j <;> fin_cases j <;> assumption, hd⟩
  exact ⟨_, hp.ofEmbedding (Fintype.equivFin ι).symm.toEmbedding, fun _ => ha _, hr⟩

theorem Fill.count {L : ℝ} (h : Fill (Box L L L) a) (hL : 0 ≤ L) :
    a ≤ packingNumber 3 L := by
  obtain ⟨n, P, _, hr⟩ := h.packing
  exact hr.trans (Nat.cast_le.mpr (by simpa using P.card_le_packingNumber hL))

/-- A cut coordinate can be increased by an arbitrarily small displacement. -/
def Cut (φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ p : Point 3, ∃ f : ℝ → Point 3, Continuous f ∧ f 0 = p ∧ ∀ t : ℝ, 0 < t →
    φ (p 0) (p 1) (p 2) < φ (f t 0) (f t 1) (f t 2)

theorem cutX : Cut fun x _ _ => x := by
  intro p
  refine ⟨fun t i => p i + if i = 0 then t else 0, ?_, ?_, ?_⟩
  · apply continuous_pi; intro i; split <;> fun_prop
  · ext; simp
  · intro t ht; simp [ht]

theorem cutY : Cut fun _ y _ => y := by
  intro p
  refine ⟨fun t i => p i + if i = 1 then t else 0, ?_, ?_, ?_⟩
  · apply continuous_pi; intro i; split <;> fun_prop
  · ext; simp
  · intro t ht; simp [ht]

theorem cutWall (t : ℝ) : Cut fun _ y z => z - t * y := by
  intro p
  refine ⟨fun u i => p i + if i = 2 then u else 0, ?_, ?_, ?_⟩
  · apply continuous_pi; intro i; split <;> fun_prop
  · ext; simp
  · intro u hu; simp [hu]

theorem cutZ : Cut fun _ _ z => z := by simpa using cutWall 0

private theorem separated {φ : ℝ → ℝ → ℝ → ℝ} (c : Cut φ) (u : ℝ)
    {q r : UnitCube 3} (hq : Fits S q) (hr : Fits T r)
    (hl : ∀ x y z, S x y z → V x y z ∧ φ x y z ≤ u)
    (hh : ∀ x y z, T x y z → V x y z ∧ u ≤ φ x y z) :
    Disjoint q.openTile r.openTile := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have ha := (hh _ _ _ (hr p (r.openTile_subset_closedTile hp'))).2
  obtain ⟨f, hf, h0, hi⟩ := c p
  have ho := q.isOpen_openTile.preimage hf
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 (by simpa [h0])
  have ht : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  exact (not_lt.mpr ((hl _ _ _ (hq _ (q.openTile_subset_closedTile (hb ht)))).2.trans ha))
    (hi _ (by positivity))

theorem Fill.join (h : Fill S a) (g : Fill T b) {φ : ℝ → ℝ → ℝ → ℝ} (c : Cut φ) (u : ℝ)
    (hl : ∀ x y z, S x y z → V x y z ∧ φ x y z ≤ u)
    (hh : ∀ x y z, T x y z → V x y z ∧ u ≤ φ x y z) : Fill V (a + b) := by
  obtain ⟨ι, f, q, hr, hc, hd, ha⟩ := h
  obtain ⟨κ, e, r, hs, hc', hd', ha'⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim q r, ?_, ?_, ?_, ?_⟩
  · simpa using add_le_add hr hs
  · rintro (i | j) p hp
    · exact (hl _ _ _ (hc i p hp)).1
    · exact (hh _ _ _ (hc' j p hp)).1
  · rintro (i | i) (j | j) hij
    · exact hd fun he => hij (congrArg Sum.inl he)
    · exact separated c u (hc i) (hc' j) hl hh
    · exact (separated c u (hc j) (hc' i) hl hh).symm
    · exact hd' fun he => hij (congrArg Sum.inr he)
  · exact Sum.rec ha ha'

/-- A family of slabs with ordered cuts. -/
theorem slices {φ : ℝ → ℝ → ℝ → ℝ} (c : Cut φ) (w : ℕ → ℝ) (hw : Monotone w)
    (n : ℕ) (r : ℕ → ℝ)
    (h : ∀ i < n, Fill (fun x y z => S x y z ∧ w i ≤ φ x y z ∧ φ x y z ≤ w (i + 1)) (r i)) :
    Fill S (∑ i ∈ range n, r i) := by
  suffices h' : Fill (fun x y z => S x y z ∧ φ x y z ≤ w n) (∑ i ∈ range n, r i) from
    h'.sub fun _ _ _ hp => hp.1
  induction n with
  | zero => exact Fill.empty (by simp)
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).join (h n (by omega)) c (w n)
      (fun _ _ _ hp => ⟨⟨hp.1, hp.2.trans (hw (by omega))⟩, hp.2⟩)
      (fun _ _ _ hp => ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩)

end SquarePacking.HypercubePacking.CubicWaste
