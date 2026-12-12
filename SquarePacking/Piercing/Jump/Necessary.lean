module

public import SquarePacking.Piercing.Jump.Diamond
public import SquarePacking.Piercing.Numbers
import Mathlib.Tactic.Linarith

/-! # Where the mᵈ piercing bound must end

Leave a gap of width 1 / √2 after the first grid interval on every axis.
A diamond in two of those directions fits in the space between grid tiles.
This gives a packing at the threshold. At every larger side its tiles can
be separated, so it gives a lower bound for closed piercing.
-/

public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking

variable {d m : ℕ}

namespace Jump

private def gridCenter (i : Fin m) : ℝ :=
  (i.val : ℝ) + 1 / 2 + if i.val = 0 then 0 else radius

private theorem center_bounds (i : Fin m) :
    (i.val : ℝ) + 1 / 2 ≤ gridCenter i ∧
      gridCenter i ≤ (i.val : ℝ) + 1 / 2 + radius := by
  unfold gridCenter
  split <;> constructor <;> linarith only [radius_pos]

private theorem separated {i j : Fin m} (h : i.val < j.val) :
    gridCenter i + 1 ≤ gridCenter j := by
  have hj : j.val ≠ 0 := by omega
  have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  have he : gridCenter j = (j.val : ℝ) + 1 / 2 + radius := by simp [gridCenter, hj]
  linarith only [he, hstep, (center_bounds i).2]

private theorem outside_gap {t : ℝ} {i : Fin m} (h : |t - gridCenter i| < 1 / 2) :
    radius / 2 < |t - (1 + radius / 2)| := by
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  by_cases hzero : i.val = 0
  · simp [gridCenter, hzero] at hi
    linarith only [hi, neg_le_abs (t - (1 + radius / 2))]
  · have hpos : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
    rw [gridCenter, ite_eq_right hzero] at lo
    linarith only [lo, hpos, le_abs_self (t - (1 + radius / 2))]

private def gridTile (u : Fin d → Fin m) : UnitCube d :=
  ⟨fun i => gridCenter (u i), .refl ℝ _⟩

private theorem grid_contained (u : Fin d → Fin m) :
    (gridTile u).closedTile ⊆ container d (m + radius) := by
  intro p hp
  have bound (i : Fin d) : 0 ≤ p i ∧ p i ≤ m + radius := by
    have h : |p i - gridCenter (u i)| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hp i
    have hi : ((u i).val : ℝ) + 1 ≤ m := by exact_mod_cast (u i).isLt
    obtain ⟨lo, top⟩ := abs_le.mp h
    obtain ⟨bot, high⟩ := center_bounds (u i)
    constructor <;> linarith only [lo, top, bot, high, hi, Nat.cast_nonneg (α := ℝ) (u i).val]
  exact ⟨fun i => (bound i).1, fun i => (bound i).2⟩

private theorem grid_disjoint {u v : Fin d → Fin m} (hne : u ≠ v) :
    Disjoint (gridTile u).openTile (gridTile v).openTile := by
  apply Set.disjoint_left.mpr
  intro p hu hv
  apply hne
  funext i
  have h : |p i - gridCenter (u i)| < 1 / 2 := UnitCube.mem_openTile.mp hu i
  have g : |p i - gridCenter (v i)| < 1 / 2 := UnitCube.mem_openTile.mp hv i
  rcases lt_trichotomy (u i).val (v i).val with hi | hi | hi
  · linarith only [separated hi, (abs_lt.mp h).2, (abs_lt.mp g).1]
  · exact Fin.ext hi
  · linarith only [separated hi, (abs_lt.mp g).2, (abs_lt.mp h).1]

private def extra {x y : Fin d} (ne : x ≠ y) : UnitCube d :=
  diamond ne (fun _ => 1 + radius / 2)

private theorem extra_contained {x y : Fin d} (ne : x ≠ y) (hm : 2 ≤ m) :
    (extra ne).closedTile ⊆ container d (m + radius) := by
  intro p hp
  obtain ⟨h, hrest⟩ := diamond_bounds ne hp
  have bound (i : Fin d) : |p i - (1 + radius / 2)| ≤ 1 := by
    by_cases hi : i = x ∨ i = y
    · rcases hi with hix | hiy <;> subst i <;>
        linarith only [h, radius_le_one, abs_nonneg (p x - (1 + radius / 2)),
          abs_nonneg (p y - (1 + radius / 2))]
    · exact (hrest i (not_or.mp hi).1 (not_or.mp hi).2).trans (by norm_num)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro i
    change 0 ≤ p i
    linarith only [(abs_le.mp (bound i)).1, radius_pos]
  · intro i
    change p i ≤ m + radius
    linarith only [(abs_le.mp (bound i)).2, radius_pos, hm']

private theorem extra_disjoint {x y : Fin d} (ne : x ≠ y) (u : Fin d → Fin m) :
    Disjoint (extra ne).openTile (gridTile u).openTile := by
  apply Set.disjoint_left.mpr
  intro p hp hu
  have hd := (diamond_bounds ne ((extra ne).openTile_subset_closedTile hp)).1
  have h (i : Fin d) : |p i - gridCenter (u i)| < 1 / 2 := UnitCube.mem_openTile.mp hu i
  linarith only [hd, outside_gap (h x), outside_gap (h y)]

/-- The additional tile uses the first two axes for its diamond section. -/
def gridDiamondPacking (hd : 2 ≤ d) (hm : 2 ≤ m) :
    Packing d (Option (Fin d → Fin m)) (m + radius) :=
  let x : Fin d := ⟨0, by omega⟩
  let y : Fin d := ⟨1, hd⟩
  have ne : x ≠ y := by simp [x, y]
  { tile := fun u => u.elim (extra ne) gridTile
    contained := by
      rintro (_ | u)
      · exact extra_contained ne hm
      · exact grid_contained u
    disjoint := by
      rintro (_ | u) (_ | v) h
      · exact (h rfl).elim
      · exact extra_disjoint ne v
      · exact (extra_disjoint ne u).symm
      · exact grid_disjoint (fun he => h (congrArg some he)) }

end Jump

/-- In dimension at least two, mᵈ points cannot suffice above m + 1 / √2. -/
theorem grid_lt_closedNumber {L : ℝ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hl : (m : ℝ) + 1 / Real.sqrt 2 < L) : m ^ d < closedNumber d L := by
  simpa using packing_le_closedNumber (Jump.gridDiamondPacking hd hm)
    (add_nonneg (Nat.cast_nonneg _) Jump.radius_pos.le) hl

end SquarePacking.Piercing
