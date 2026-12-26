module

public import SquarePacking.Geometry.ContactChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining unit-square packings in regions

Use tile interiors for cuts, so neighbours may touch. The angle of each tile is
kept literally unchanged even under a quarter turn of a whole region.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

/-- Lower bounds on the total and on each angle, witnessed by a single family. -/
def Supplies (A : Set ℝ) (U : Set Point) (b : ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → UnitSquare), b ≤ n ∧
    (∀ i, (f i).angle ∈ A) ∧ (∀ i, (f i).openTile ⊆ U) ∧
    (Pairwise fun i j => Disjoint (f i).openTile (f j).openTile) ∧
    ∀ θ, p θ ≤ ∑ i, if (f i).angle = θ then (1 : ℝ) else 0

/-- At least b tiles with angles in A and interiors in U. -/
def Fits (A : Set ℝ) (U : Set Point) (b : ℝ) : Prop := Supplies A U b 0

/-- A contribution of b tiles at angle θ. -/
def atAngle (θ b : ℝ) (x : ℝ) : ℝ := if x = θ then b else 0

theorem atAngle_mono (θ : ℝ) {b d : ℝ} (le : d ≤ b) : atAngle θ d ≤ atAngle θ b := by
  intro x
  unfold atAngle
  split <;> simp [le]

def box (w h : ℝ) : Set Point := {z | 0 < z.1 ∧ z.1 < w ∧ 0 < z.2 ∧ z.2 < h}

/-- Tile with a specified starting vertex, with the axes in positive order. -/
def tileAt (θ x y : ℝ) : UnitSquare :=
  ⟨(x + (Real.cos θ - Real.sin θ) / 2, y + (Real.sin θ + Real.cos θ) / 2), θ⟩

theorem inside_tile {θ x y : ℝ} {z : Point} (h : z ∈ (tileAt θ x y).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = x + u * Real.cos θ - v * Real.sin θ ∧
      z.2 = y + u * Real.sin θ + v * Real.cos θ := by
  let q := tileAt θ x y
  have hu : (q.coord z).1 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := h.1
  have hv : (q.coord z).2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := h.2
  refine ⟨(q.coord z).1 + 1 / 2, (q.coord z).2 + 1 / 2, by linarith [hu.1],
    by linarith [hu.2], by linarith [hv.1], by linarith [hv.2], ?_, ?_⟩
  · have hx := congrArg Prod.fst (q.verticalLine_coord z)
    simp only [UnitSquare.verticalLine, q, tileAt] at hx ⊢
    linarith
  · have hy := congrArg Prod.snd (q.verticalLine_coord z)
    simp only [UnitSquare.verticalLine, q, tileAt] at hy ⊢
    linarith

/-- Unit intervals based at integers have disjoint interiors. -/
theorem index_eq {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (e : (i : ℝ) + x = j + y) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · exact h
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

namespace Supplies

variable {A : Set ℝ} {U V T : Set Point} {b d : ℝ} {p q : ℝ → ℝ}

theorem of_family {ι : Type*} [Fintype ι] (f : ι → UnitSquare) (n : b ≤ Fintype.card ι)
    (ang : ∀ i, (f i).angle ∈ A) (inside : ∀ i, (f i).openTile ⊆ U)
    (sep : ∀ i j z, z ∈ (f i).openTile → z ∈ (f j).openTile → i = j)
    (count : ∀ θ, p θ ≤ ∑ i, if (f i).angle = θ then (1 : ℝ) else 0) : Supplies A U b p := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, f ∘ e, n, fun i => ang _, fun i => inside _, fun i j hij =>
    disjoint_left.mpr fun {_} hz hz' => hij (e.injective (sep _ _ _ hz hz')), fun θ => ?_⟩
  exact (count θ).trans_eq (e.sum_comp (fun i => if (f i).angle = θ then (1 : ℝ) else 0)).symm

theorem mono (h : Supplies A U b p) (sub : U ⊆ V) (le : d ≤ b) (cnt : q ≤ p) :
    Supplies A V d q := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := h
  exact ⟨n, f, le.trans hn, ha, fun i => (hu i).trans sub, hd, fun θ => (cnt θ).trans (hc θ)⟩

theorem lower (h : Supplies A U b p) (le : d ≤ b) (cnt : q ≤ p) :
    Supplies A U d q := h.mono Subset.rfl le cnt

theorem forget (h : Supplies A U b p) : Fits A U b := by
  obtain ⟨n, f, hn, ha, hu, hd, -⟩ := h
  exact ⟨n, f, hn, ha, hu, hd, fun _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num⟩

theorem add (h : Supplies A U b p) (g : Supplies A V d q) (sub : U ⊆ T) (sub' : V ⊆ T)
    (sep : ∀ z ∈ U, z ∈ V → False) : Supplies A T (b + d) (p + q) := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := h
  obtain ⟨m, f', hm, ha', hv, hd', hc'⟩ := g
  apply of_family (Sum.elim f f')
  · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact add_le_add hn hm
  · exact fun i => Sum.rec ha ha' i
  · rintro (i | i)
    · exact (hu i).trans sub
    · exact (hv i).trans sub'
  · rintro (i | i) (j | j) z hz hz'
    · exact congrArg Sum.inl (by_contra fun h => disjoint_left.mp (hd h) hz hz')
    · exact (sep z (hu _ hz) (hv _ hz')).elim
    · exact (sep z (hu _ hz') (hv _ hz)).elim
    · exact congrArg Sum.inr (by_contra fun h => disjoint_left.mp (hd' h) hz hz')
  · intro θ
    rw [Pi.add_apply, Fintype.sum_sum_type]
    exact add_le_add (hc θ) (hc' θ)

theorem move (h : Supplies A U b p) (x y : ℝ)
    (inside : ∀ z ∈ U, (x + z.1, y + z.2) ∈ V) : Supplies A V b p := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := h
  let g := fun i => UnitSquare.mk (x + (f i).center.1, y + (f i).center.2) (f i).angle
  have pull (i : Fin n) (z : Point) (hz : z ∈ (g i).openTile) :
      (z.1 - x, z.2 - y) ∈ (f i).openTile := by
    have e : (f i).coord (z.1 - x, z.2 - y) = (g i).coord z := by
      ext <;> simp only [UnitSquare.coord, g] <;> ring
    simpa only [UnitSquare.openTile, mem_preimage, e] using hz
  refine ⟨n, g, hn, ha, fun i z hz => ?_, fun i j hij => disjoint_left.mpr fun {z} h₁ h₂ =>
    disjoint_left.mp (hd hij) (pull i z h₁) (pull j z h₂), hc⟩
  simpa using inside _ (hu i (pull i z hz))

theorem turn (h : Supplies A U b p) (x y : ℝ)
    (inside : ∀ z ∈ U, (x - z.2, y + z.1) ∈ V) : Supplies A V b p := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := h
  let g := fun i => UnitSquare.mk (x - (f i).center.2, y + (f i).center.1) (f i).angle
  have pull (i : Fin n) (z : Point) (hz : z ∈ (g i).openTile) :
      (z.2 - y, x - z.1) ∈ (f i).openTile := by
    have e : (f i).coord (z.2 - y, x - z.1) = (((g i).coord z).2, -((g i).coord z).1) := by
      ext <;> simp only [UnitSquare.coord, g] <;> ring
    simp only [UnitSquare.openTile, mem_preimage, mem_prod, mem_Ioo, e] at hz ⊢
    exact ⟨hz.2, by constructor <;> linarith [hz.1.1, hz.1.2]⟩
  refine ⟨n, g, hn, ha, fun i z hz => ?_, fun i j hij => disjoint_left.mpr fun {z} h₁ h₂ =>
    disjoint_left.mp (hd hij) (pull i z h₁) (pull j z h₂), hc⟩
  simpa using inside _ (hu i (pull i z hz))

theorem halfTurn (h : Supplies A U b p) (x y : ℝ)
    (inside : ∀ z ∈ U, (x - z.1, y - z.2) ∈ V) : Supplies A V b p := by
  have aux : Supplies A ((fun z : Point => (-z.2, z.1)) '' U) b p :=
    h.turn 0 0 fun z hz => by simpa using mem_image_of_mem (fun z : Point => (-z.2, z.1)) hz
  apply aux.turn x y
  rintro _ ⟨z, hz, rfl⟩
  simpa [sub_eq_add_neg] using inside z hz

theorem toPacking {w h : ℝ} (hU : Supplies A (box w h) b p) :
    ∃ (n : ℕ) (P : Packing (Fin n) w h), b ≤ n ∧ (∀ i, (P.tile i).angle ∈ A) ∧
      ∀ θ, p θ ≤ ∑ i, if (P.tile i).angle = θ then (1 : ℝ) else 0 := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := hU
  have inside (i : Fin n) : (f i).closedTile ⊆ rect w h := by
    rw [← (f i).closure_openTile]
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro z hz
    obtain ⟨a,b',c,d⟩ := hu i hz
    exact ⟨⟨a.le,b'.le⟩, c.le,d.le⟩
  exact ⟨n, ⟨f, inside, hd⟩, hn, ha, hc⟩

end Supplies

namespace Fits

variable {A : Set ℝ} {U V T : Set Point} {b d : ℝ}

theorem of_family {ι : Type*} [Fintype ι] (f : ι → UnitSquare) (n : b ≤ Fintype.card ι)
    (ang : ∀ i, (f i).angle ∈ A) (inside : ∀ i, (f i).openTile ⊆ U)
    (sep : ∀ i j z, z ∈ (f i).openTile → z ∈ (f j).openTile → i = j) : Fits A U b :=
  Supplies.of_family f n ang inside sep fun _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem mono (h : Fits A U b) (sub : U ⊆ V) (le : d ≤ b) : Fits A V d :=
  Supplies.mono h sub le le_rfl

theorem lower (h : Fits A U b) (le : d ≤ b) : Fits A U d := h.mono Subset.rfl le

theorem add (h : Fits A U b) (g : Fits A V d) (sub : U ⊆ T) (sub' : V ⊆ T)
    (sep : ∀ z ∈ U, z ∈ V → False) : Fits A T (b + d) :=
  (Supplies.add h g sub sub' sep).forget

theorem move (h : Fits A U b) (x y : ℝ)
    (inside : ∀ z ∈ U, (x + z.1, y + z.2) ∈ V) : Fits A V b :=
  Supplies.move h x y inside

theorem turn (h : Fits A U b) (x y : ℝ)
    (inside : ∀ z ∈ U, (x - z.2, y + z.1) ∈ V) : Fits A V b :=
  Supplies.turn h x y inside

theorem single {θ : ℝ} (h : Fits {θ} U b) (ha : θ ∈ A) :
    Supplies A U b (atAngle θ b) := by
  obtain ⟨n, f, hn, ang, hu, hd, -⟩ := h
  have eq (i) : (f i).angle = θ := ang i
  refine ⟨n, f, hn, fun i => (eq i).symm ▸ ha, hu, hd, fun x => ?_⟩
  by_cases e : x = θ
  · subst x
    simpa [eq, atAngle] using hn
  · simp [eq, atAngle, e, Ne.symm e]

theorem halfTurn (h : Fits A U b) (x y : ℝ)
    (inside : ∀ z ∈ U, (x - z.1, y - z.2) ∈ V) : Fits A V b :=
  Supplies.halfTurn h x y inside

theorem grid (ha : 0 ∈ A) (m n : ℕ) : Fits A (box m n) (m * (n : ℝ)) := by
  let f (i : Fin m × Fin n) := tileAt 0 i.1 i.2
  have bounds (i : Fin m × Fin n) {z : Point} (hz : z ∈ (f i).openTile) :
      i.1.val < z.1 ∧ z.1 < i.1.val + 1 ∧ i.2.val < z.2 ∧ z.2 < i.2.val + 1 := by
    obtain ⟨u, v, hu, hu', hv, hv', hx, hy⟩ := inside_tile hz
    simp only [Real.cos_zero, Real.sin_zero] at hx hy
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  apply of_family f (by simp) (fun _ => ha)
  · intro i z hz
    obtain ⟨a,b,c,d⟩ := bounds i hz
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1.val],
      b.trans_le (by exact_mod_cast i.1.isLt),
      by linarith [Nat.cast_nonneg (α := ℝ) i.2.val], d.trans_le (by exact_mod_cast i.2.isLt)⟩
  · intro i j z hi hj
    obtain ⟨a,b,c,d⟩ := bounds i hi
    obtain ⟨e,f',g,k⟩ := bounds j hj
    exact Prod.ext (Fin.ext (index_eq (x := z.1 - i.1.val) (y := z.1 - j.1.val)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)))
      (Fin.ext (index_eq (x := z.2 - i.2.val) (y := z.2 - j.2.val)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)))

theorem toPacking {w h : ℝ} (p : Fits A (box w h) b) :
    ∃ (n : ℕ) (P : Packing (Fin n) w h), b ≤ n ∧ ∀ i, (P.tile i).angle ∈ A := by
  obtain ⟨n, P, hn, ha, -⟩ := Supplies.toPacking p
  exact ⟨n, P, hn, ha⟩

/-- For an integer target, discard any surplus tiles while retaining the allowed angles. -/
theorem toPackingExact {w h : ℝ} {n : ℕ} (p : Fits A (box w h) n) :
    ∃ P : Packing (Fin n) w h, ∀ i, (P.tile i).angle ∈ A := by
  obtain ⟨m, P, count, angles⟩ := p.toPacking
  have le : n ≤ m := by exact_mod_cast count
  exact ⟨P.firstTiles le, fun i => angles (Fin.castLE le i)⟩

end Fits

end SquarePacking.WastedSpace.Staircase
