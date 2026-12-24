module

public import SquarePacking.Deficiency.Basic
public import SquarePacking.WastedSpace.Staircase.Regions
import Mathlib.Tactic.Linarith

/-! # Strict packing with a reserved corner

Keep the clearance as a parameter. A notch refers to the bottom left
half - by - one rectangle. All cuts are tested on tile interiors.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase

abbrev Fit := Fits (Set.univ : Set ℝ)

def room (k d : ℝ) (p : Point) : Prop :=
  d < p.1 ∧ p.1 < k - d ∧ d < p.2 ∧ p.2 < k - d

def free (p : Point) : Prop := 1 / 2 ≤ p.1 ∨ 1 ≤ p.2

def Notched (k : ℕ) (n : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Fit {p | room k d p ∧ free p} n

theorem room.mono {k d e : ℝ} {p : Point} (h : room k d p) (le : e ≤ d) :
    room k e p := by
  obtain ⟨a, b, c, f⟩ := h
  exact ⟨le.trans_lt a, by linarith, le.trans_lt c, by linarith⟩

theorem strict {k : ℕ} (hk : 1 ≤ k) :
    ∃ d : ℝ, 0 < d ∧ Fit {p | room k d p} (strictPackingNumber k) := by
  let n := strictPackingNumber k
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_attained n
  have small : minimumSide n < k := minimumSide_strictPackingNumber hk
  let d := ((k : ℝ) - minimumSide n) / 4
  have f : Fit (box (minimumSide n) (minimumSide n)) n := by
    apply Fits.of_family P.tile (by simp) (by simp)
    · intro i p hp
      exact ⟨(P.openTile_subset i hp).1.1, (P.openTile_subset i hp).1.2,
        (P.openTile_subset i hp).2.1, (P.openTile_subset i hp).2.2⟩
    · intro i j p hi hj
      exact by_contra fun h => disjoint_left.mp (P.disjoint h) hi hj
  refine ⟨d, by unfold d; linarith, f.move (2 * d) (2 * d) ?_⟩
  rintro z ⟨a, b, c, g⟩
  simp only [mem_ofPred_eq, room, d]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem count {k : ℕ} (hk : 1 ≤ k) {n d : ℝ} (hd : 0 < d)
    (f : Fit {p | room k d p} n) : n ≤ strictPackingNumber k := by
  let e := min d (1 / 2)
  have he : 0 < e := lt_min hd (by norm_num)
  have g : Fit (box (k - e) (k - e)) n := f.mono (by
    intro z hz
    obtain ⟨a, b, c, g⟩ := room.mono hz (min_le_left d (1 / 2))
    exact ⟨he.trans a, b, he.trans c, g⟩) le_rfl
  obtain ⟨m, P, size, _⟩ := Fits.toPacking g
  have hn : 0 ≤ (k : ℝ) - e := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [show e ≤ 1 / 2 from min_le_right ..]
  have bound := P.card_le_strictPackingNumber hn (sub_lt_self (k : ℝ) he)
  exact size.trans (Nat.cast_le.mpr (by simpa using bound))

theorem Notched.count_le {k : ℕ} (hk : 1 ≤ k) {n : ℝ} (h : Notched k n) :
    n ≤ strictPackingNumber k := by
  obtain ⟨d, hd, f⟩ := h
  exact count hk hd (f.mono (fun _ hz => hz.1) le_rfl)

theorem reflectY {U V : Set Point} {n : ℝ} (f : Fit U n) (k : ℝ)
    (inside : ∀ p ∈ U, (p.1, k - p.2) ∈ V) : Fit V n := by
  obtain ⟨m, q, hm, _, hq, disj, _⟩ := f
  let g (i) : UnitSquare := ⟨((q i).center.1, k - (q i).center.2), -(q i).angle⟩
  have pull (i) {z : Point} (hz : z ∈ (g i).openTile) :
      (z.1, k - z.2) ∈ (q i).openTile := by
    have eq : (g i).coord z =
        (((q i).coord (z.1, k - z.2)).1, -((q i).coord (z.1, k - z.2)).2) := by
      ext <;> simp [UnitSquare.coord, g] <;> ring
    simp only [UnitSquare.openTile, mem_preimage, eq, mem_prod, mem_Ioo] at hz ⊢
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  apply Fits.of_family g (by simpa using hm) (by simp)
  · intro i z hz
    simpa using inside _ (hq i (pull i hz))
  · intro i j z hi hj
    exact by_contra fun h => disjoint_left.mp (disj h) (pull i hi) (pull j hj)

theorem transpose {U V : Set Point} {n : ℝ} (f : Fit U n)
    (inside : ∀ p ∈ U, p.swap ∈ V) : Fit V n := by
  have g : Fit ((fun z : Point => (z.1, 0 - z.2)) '' U) n :=
    reflectY f 0 fun z hz => mem_image_of_mem _ hz
  apply g.turn 0 0
  rintro _ ⟨p, hp, rfl⟩
  simpa [Prod.swap] using inside _ hp

end SquarePacking.Deficiency.Steps
