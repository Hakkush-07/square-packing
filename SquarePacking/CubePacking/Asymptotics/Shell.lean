module

public import SquarePacking.HypercubePacking.Deficiency
import SquarePacking.HypercubePacking.Extrusion
import SquarePacking.HypercubePacking.WallNeighborhood
import Mathlib.Tactic.FinCases

/-! # Adding a shell of unit thickness to a cubic packing

The origin remains fixed. The shell splits into three face slabs, three edge boxes,
and a unit corner. Section 9 of the cubic asymptotics paper. -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SquarePacking.HypercubePacking

namespace Shell

-- A face is marked by its normal and an edge by its longitudinal direction.
private abbrev Cell := Bool × Option (Fin 3)

private def high : Cell → Fin 3 → Bool
  | (b, none), _ => b
  | (b, some i), j => if j = i then !b else b

private theorem high_injective : Function.Injective high := by decide

private def interval (x : ℝ) (b : Bool) := if b then Icc x (x + 1) else Icc 0 x

private def box (x : ℝ) (s : Cell) : Set (Point 3) :=
  univ.pi fun j => interval x (high s j)

private structure Pieces (x : ℝ) (s : Cell) (α : Type) where
  tile : α → UnitCube 3
  contained : ∀ a, (tile a).closedTile ⊆ box x s
  disjoint : Pairwise fun a b => Disjoint (tile a).openTile (tile b).openTile

private theorem cell_unique {x : ℝ} {s t : Cell} {q r : UnitCube 3} {p : Point 3}
    (hs : q.closedTile ⊆ box x s) (ht : r.closedTile ⊆ box x t)
    (hp : p ∈ q.openTile) (hp' : p ∈ r.openTile) : s = t := by
  have inside {a : UnitCube 3} {u : Cell} (ha : a.closedTile ⊆ box x u) (h : p ∈ a.openTile) :
      ∀ j, p j ∈ interior (interval x (high u j)) := by
    rw [← a.interior_closedTile] at h
    have hh := interior_mono ha h
    rwa [box, interior_pi_set finite_univ, mem_univ_pi] at hh
  apply high_injective
  funext j
  have h₁ := inside hs hp j
  have h₂ := inside ht hp' j
  cases a : high s j <;> cases b : high t j <;> try rfl
  all_goals
    simp [a, b, interval, interior_Icc] at h₁ h₂
    linarith

private def core {n : ℕ} {x : ℝ} (P : Packing 3 (Fin n) x) :
    Pieces x (false, none) (Fin n) where
  tile := P.tile
  contained i _ hp := mem_univ_pi.mpr fun j => ⟨(P.contained i hp).1 j, (P.contained i hp).2 j⟩
  disjoint := P.disjoint

private def face {n : ℕ} {x : ℝ} (P : Packing 2 (Fin n) x) (i : Fin 3) :
    Pieces x (false, some i) (Fin n) where
  tile a := ((P.tile a).extrude x).inWallChart i 0
  contained a p hp := by
    rw [UnitCube.closedTile_inWallChart] at hp
    obtain ⟨hz, hq⟩ := UnitCube.mem_closedTile_extrude.mp hp
    have hz' : p i ∈ Icc x (x + 1) := by simpa [wallChart] using hz
    have hb := P.contained a hq
    apply mem_univ_pi.mpr
    intro j
    obtain ⟨j, rfl⟩ := (Equiv.swap 0 i).surjective j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [high, interval] using hz'
    · have hne : Equiv.swap 0 i k.succ ≠ i := by
        intro h
        exact k.succ_ne_zero ((Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm))
      simpa [high, interval, hne, wallChart] using And.intro (hb.1 k) (hb.2 k)
  disjoint a b hab := by
    change Disjoint (((P.tile a).extrude x).inWallChart i 0).openTile
      (((P.tile b).extrude x).inWallChart i 0).openTile
    simp only [UnitCube.openTile_inWallChart]
    apply Disjoint.preimage
    exact disjoint_left.mpr fun p ha hb =>
      disjoint_left.mp (P.disjoint hab) (UnitCube.mem_openTile_extrude.mp ha).2
        (UnitCube.mem_openTile_extrude.mp hb).2

private def aligned (o : Point 3) : UnitCube 3 :=
  ⟨fun j => o j + 1 / 2, LinearIsometryEquiv.refl ℝ _⟩

private theorem aligned_bounds {p o : Point 3} (hp : p ∈ (aligned o).closedTile) (j : Fin 3) :
    o j ≤ p j ∧ p j ≤ o j + 1 := by
  have h : |p j - (o j + 1 / 2)| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hp j
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

private def edge {x : ℝ} (hx : 0 ≤ x) (i : Fin 3) :
    Pieces x (true, some i) (Fin ⌊x⌋₊) where
  tile a := aligned fun j => if j = i then (a : ℝ) else x
  contained a p hp := by
    apply mem_univ_pi.mpr
    intro j
    have h := aligned_bounds hp j
    by_cases e : j = i
    · subst j
      simp only [high, interval, eq_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mem_Icc]
          at h ⊢
      have ha : (a : ℝ) + 1 ≤ (⌊x⌋₊ : ℕ) := by exact_mod_cast a.isLt
      exact ⟨(Nat.cast_nonneg _).trans h.1, h.2.trans (ha.trans (Nat.floor_le hx))⟩
    · simpa [high, interval, e] using h
  disjoint a b hab := by
    apply disjoint_left.mpr
    intro p ha hb
    have bound (c : Fin ⌊x⌋₊) (h : p ∈ (aligned (fun j => if j = i then (c : ℝ) else x)).openTile) :
        (c : ℝ) < p i ∧ p i < (c : ℝ) + 1 := by
      have hcoord : |p i - ((if i = i then (c : ℝ) else x) + 1 / 2)| < 1 / 2 :=
        UnitCube.mem_openTile.mp h i
      simp only [ite_true, eq_self] at hcoord
      constructor <;> linarith [(abs_lt.mp hcoord).1, (abs_lt.mp hcoord).2]
    have h₁ := bound a ha
    have h₂ := bound b hb
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      linarith

private def corner (x : ℝ) : Pieces x (true, none) Unit where
  tile _ := aligned fun _ => x
  contained _ _ hp := mem_univ_pi.mpr fun j => aligned_bounds hp j
  disjoint _ _ h := (h (Subsingleton.elim ..)).elim

private def TileIndex (n m e : ℕ) : Cell → Type
  | (false, none) => Fin n
  | (false, some _) => Fin m
  | (true, none) => Unit
  | (true, some _) => Fin e

private instance indexFintype (n m e : ℕ) (s : Cell) : Fintype (TileIndex n m e s) := by
  rcases s with ⟨(_ | _), (_ | i)⟩ <;> unfold TileIndex <;> infer_instance

private theorem card_indices (n m e : ℕ) :
    Fintype.card ((s : Cell) × TileIndex n m e s) = n + 3 * m + 3 * e + 1 := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  simp [Fintype.sum_option, TileIndex]
  omega

private def assemble {x : ℝ} {I : Cell → Type} (hx : 0 ≤ x)
    (pieces : ∀ s, Pieces x s (I s)) : Packing 3 ((s : Cell) × I s) (x + 1) where
  tile a := (pieces a.1).tile a.2
  contained a p hp := by
    have h := mem_univ_pi.mp ((pieces a.1).contained a.2 hp)
    suffices hb : ∀ j, 0 ≤ p j ∧ p j ≤ x + 1 from ⟨fun j => (hb j).1, fun j => (hb j).2⟩
    intro j
    have hj := h j
    cases e : high a.1 j <;> simp [interval, e] at hj <;> constructor <;> linarith [hj.1,hj.2]
  disjoint := by
    rintro ⟨s,a⟩ ⟨t,b⟩ hne
    apply disjoint_left.mpr
    intro p ha hb
    obtain rfl := cell_unique ((pieces s).contained a) ((pieces t).contained b) ha hb
    exact disjoint_left.mp ((pieces s).disjoint (fun he => hne (congrArg (Sigma.mk s) he))) ha hb

end Shell

open Shell in
/-- The capacity gained by adding three planar packings, three rows and one corner. -/
theorem packingNumber_three_shell {x : ℝ} (hx : 0 ≤ x) :
    packingNumber 3 x + 3 * packingNumber 2 x + 3 * ⌊x⌋₊ + 1 ≤ packingNumber 3 (x + 1) := by
  obtain ⟨P⟩ := packingNumber_attained 3 x
  obtain ⟨Q⟩ := packingNumber_attained 2 x
  let pieces (s : Shell.Cell) :
      Pieces x s (TileIndex (packingNumber 3 x) (packingNumber 2 x) ⌊x⌋₊ s) :=
    match s with
    | (false, none) => core P
    | (false, some i) => face Q i
    | (true, none) => corner x
    | (true, some i) => edge hx i
  simpa only [card_indices] using (assemble hx pieces).card_le_packingNumber (by linarith)

/-- Proposition 9.1 for all nonnegative real sides. The edge contribution is
three times the fractional part of the side. -/
theorem minimumWaste_three_shell {x : ℝ} (hx : 0 ≤ x) :
    minimumWaste 3 (x + 1) ≤ minimumWaste 3 x + 3 * minimumWaste 2 x +
      3 * (x - ⌊x⌋₊) := by
  have h := packingNumber_three_shell hx
  have h' : (packingNumber 3 x : ℝ) + 3 * packingNumber 2 x + 3 * ⌊x⌋₊ + 1 ≤
      packingNumber 3 (x + 1) := by exact_mod_cast h
  unfold minimumWaste
  linarith only [h', show (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 by ring]

/-- Taking sides just below an integer gives the recurrence for strict deletions. -/
theorem packingDeficiency_three_shell {k : ℕ} (hk : 0 < k) :
    packingDeficiency 3 (k + 1) ≤ packingDeficiency 3 k + 3 * packingDeficiency 2 k + 3 := by
  have hnear : ∀ᶠ x : ℝ in 𝓝[<] (k : ℝ), (k : ℝ) - 1 < x ∧ x < k :=
    Ioo_mem_nhdsLT (by linarith)
  obtain ⟨x, h₃, h₂, hlo, hhi⟩ := ((packingNumber_left_plateau (d := 3) hk).and
    ((packingNumber_left_plateau (d := 2) hk).and hnear)).exists
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 ≤ x := by linarith
  have hfloor : k - 1 ≤ ⌊x⌋₊ := Nat.le_floor (by
    rw [Nat.cast_sub hk, Nat.cast_one]; exact hlo.le)
  have h := (packingNumber_three_shell hx).trans (packingNumber_le_strict (d := 3)
    (k := k + 1) (by linarith : 0 ≤ x + 1) (by push_cast; linarith))
  rw [h₃, h₂] at h
  have hp : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
  have h₁ := strictPackingNumber_le_pow 3 k
  have h₂' := strictPackingNumber_le_pow 2 k
  have h₃' := strictPackingNumber_le_pow 3 (k + 1)
  unfold packingDeficiency
  omega

end SquarePacking.HypercubePacking
