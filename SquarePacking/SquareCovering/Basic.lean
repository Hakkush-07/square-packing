module

public import SquarePacking.Geometry.ExteriorGrid
public import SquarePacking.Geometry.LocalOrientation
public import Mathlib.Data.Set.Card

/-! # Covering by closed unit squares

A cover may overlap and extend outside the target. Its cost is the number
of indices, so coincident tiles count with multiplicity. The orientation
budget is positive, with `⊤` for unrestricted covers and `3` for at most
three orientations. Each cover can choose its own angles.

All grid bounds for a square of side `L` assume `0 < L`. At zero the closed
target is a singleton, which requires one tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.SquareCovering

variable {ι κ : Type*} {tile : ι → UnitSquare} {U V : Set Point}
    {b d : ℕ∞} {L R : ℝ} {n m : ℕ}

/-- Every point of the target, including every boundary point, belongs to a tile. -/
def Covers (tile : ι → UnitSquare) (U : Set Point) : Prop :=
  ∀ p ∈ U, ∃ i, p ∈ (tile i).closedTile

/-- The number of different angles modulo a quarter turn is at most `b`. -/
def UsesAtMost (tile : ι → UnitSquare) (b : ℕ∞) : Prop :=
  (range fun i => orientation (tile i).angle).encard ≤ b

theorem Covers.mono (h : Covers tile U) (sub : V ⊆ U) : Covers tile V :=
  fun p hp => h p (sub hp)

theorem Covers.comp (h : Covers tile U) {f : κ → ι} (hf : Function.Surjective f) :
    Covers (tile ∘ f) U := by
  intro p hp
  obtain ⟨i, hi⟩ := h p hp
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, hi⟩

theorem UsesAtMost.comp (h : UsesAtMost tile b) (f : κ → ι) :
    UsesAtMost (tile ∘ f) b :=
  (encard_mono (range_comp_subset_range f (fun i => orientation (tile i).angle))).trans h

theorem UsesAtMost.mono (h : UsesAtMost tile b) (le : b ≤ d) : UsesAtMost tile d :=
  le_trans h le

@[simp] theorem usesAtMost_top (tile : ι → UnitSquare) : UsesAtMost tile ⊤ := le_top

/-- A common list of orientations works even if some entries are unused. -/
theorem usesAtMost_of_mem {S : Finset Real.Angle} (size : (S.card : ℕ∞) ≤ b)
    (angles : ∀ i, orientation (tile i).angle ∈ S) : UsesAtMost tile b := by
  rw [← encard_coe_eq_coe_finsetCard] at size
  exact (encard_mono (range_subset_iff.mpr angles)).trans size

/-- The same finite-list convention as for packings, with the list chosen per cover. -/
theorem usesAtMost_iff {j : ℕ} : UsesAtMost tile j ↔
    ∃ S : Finset Real.Angle, S.card ≤ j ∧ ∀ i, orientation (tile i).angle ∈ S := by
  constructor
  · intro h
    unfold UsesAtMost at h
    have fin := finite_of_encard_le_coe h
    rw [fin.encard_eq_coe_toFinset_card, ENat.natCast_le_natCast] at h
    exact ⟨fin.toFinset, h, fun i => fin.mem_toFinset.mpr (mem_range_self i)⟩
  · rintro ⟨S, size, angles⟩
    exact usesAtMost_of_mem (ENat.natCast_le_natCast.mpr size) angles

/-- Subadditivity counts the entire area of every tile, including any overhang. -/
theorem Covers.area_le_card [Fintype ι] {w h : ℝ} (c : Covers tile (rect w h))
    (hw : 0 ≤ w) (hh : 0 ≤ h) : w * h ≤ Fintype.card ι := by
  have sub : rect w h ⊆ ⋃ i, (tile i).closedTile := fun p hp => mem_iUnion.mpr (c p hp)
  have vol : volume (rect w h) ≤ Fintype.card ι := by
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    simp [tsum_fintype]
  rw [Packing.volume_rect hw] at vol
  simpa [ENNReal.toReal_ofReal (mul_nonneg hw hh)] using
    ENNReal.toReal_mono (by simp) vol

/-- At the far endpoint use the last closed cell. -/
theorem grid_interval {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) k) :
    ∃ i : Fin k, x ∈ Icc (i.val : ℝ) (i.val + 1) := by
  rcases hx.2.eq_or_lt with rfl | lt
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    simp only [mem_Icc]
    exact ⟨by exact_mod_cast (Nat.sub_le k 1), by exact_mod_cast (show k ≤ k - 1 + 1 by omega)⟩
  · exact ⟨⟨⌊x⌋₊, (Nat.floor_lt hx.1).mpr lt⟩, Nat.floor_le hx.1,
      (Nat.lt_floor_add_one x).le⟩

/-- The upright grid, indexed by column and row. -/
def grid (w h : ℕ) (i : Fin w × Fin h) : UnitSquare :=
  gridSquare (i.1.val, i.2.val)

theorem grid_covers {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    Covers (grid w h) (rect w h) := by
  intro p hp
  obtain ⟨i, hi⟩ := grid_interval hw hp.1
  obtain ⟨j, hj⟩ := grid_interval hh hp.2
  refine ⟨(i, j), ?_⟩
  simpa only [grid, gridSquare_closed, Int.cast_natCast, mem_prod] using And.intro hi hj

theorem grid_usesAtMost (w h : ℕ) (hb : 1 ≤ b) : UsesAtMost (grid w h) b := by
  apply usesAtMost_of_mem (S := {orientation 0})
  · simpa using hb
  · exact fun _ => Finset.mem_singleton_self _

/-- An actual cover of the square of side `L` by `n` indexed tiles. -/
def CanCover (b : ℕ∞) (n : ℕ) (L : ℝ) : Prop :=
  ∃ tile : Fin n → UnitSquare, Covers tile (rect L L) ∧ UsesAtMost tile b

theorem canCover_top : CanCover ⊤ n L ↔
    ∃ tile : Fin n → UnitSquare, Covers tile (rect L L) := by
  simp [CanCover]

theorem CanCover.of_fintype [Fintype ι] (h : Covers tile (rect L L))
    (angles : UsesAtMost tile b) : CanCover b (Fintype.card ι) L :=
  let e := (Fintype.equivFin ι).symm
  ⟨tile ∘ e, h.comp e.surjective, angles.comp e⟩

theorem CanCover.grid {k : ℕ} (hb : 1 ≤ b) (hk : 0 < k) : CanCover b (k ^ 2) k := by
  simpa [sq] using CanCover.of_fintype (grid_covers hk hk) (grid_usesAtMost k k hb)

theorem CanCover.shrink (h : CanCover b n L) (le : R ≤ L) : CanCover b n R := by
  obtain ⟨f, c, a⟩ := h
  exact ⟨f, c.mono (prod_mono (Icc_subset_Icc le_rfl le) (Icc_subset_Icc le_rfl le)), a⟩

theorem CanCover.relax (h : CanCover b n L) (le : b ≤ d) : CanCover d n L := by
  obtain ⟨f, c, a⟩ := h
  exact ⟨f, c, a.mono le⟩

theorem CanCover.positive (h : CanCover b n L) (hL : 0 ≤ L) : 0 < n := by
  obtain ⟨_, c, _⟩ := h
  obtain ⟨i, _⟩ := c (0, 0) ⟨⟨le_rfl, hL⟩, le_rfl, hL⟩
  exact i.pos

/-- Extra indices can repeat any tile without introducing a new orientation. -/
theorem CanCover.pad (h : CanCover b n L) (hL : 0 ≤ L) (le : n ≤ m) : CanCover b m L := by
  have : Nonempty (Fin n) := ⟨⟨0, h.positive hL⟩⟩
  obtain ⟨f, c, a⟩ := h
  obtain ⟨g, hg⟩ := (Fin.castLE_injective le).hasLeftInverse
  exact ⟨f ∘ g, c.comp hg.surjective, a.comp g⟩

theorem CanCover.area (h : CanCover b n L) (hL : 0 ≤ L) : L ^ 2 ≤ n := by
  obtain ⟨_, c, _⟩ := h
  simpa [sq] using c.area_le_card hL hL

/-- The minimum tile count `N(L)` for an orientation budget `b ≥ 1`. -/
def number (b : ℕ∞) (L : ℝ) : ℕ := sInf {n | CanCover b n L}

/-- Minimum excess over the area, `C(L)`. -/
def excess (b : ℕ∞) (L : ℝ) : ℝ := number b L - L ^ 2

theorem CanCover.number_le (h : CanCover b n L) : number b L ≤ n :=
  Nat.sInf_le (s := {n | CanCover b n L}) h

theorem number_attained (hb : 1 ≤ b) (L : ℝ) : CanCover b (number b L) L := by
  let k := max 1 ⌈L⌉₊
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have le : L ≤ k := (Nat.le_ceil L).trans (Nat.cast_le.mpr (le_max_right ..))
  exact Nat.sInf_mem (s := {n | CanCover b n L}) ⟨k ^ 2, (CanCover.grid hb hk).shrink le⟩

theorem number_le_iff (hb : 1 ≤ b) (hL : 0 ≤ L) :
    number b L ≤ n ↔ CanCover b n L :=
  ⟨(number_attained hb L).pad hL, CanCover.number_le⟩

theorem number_mono (hb : 1 ≤ b) : Monotone (number b) :=
  fun _ _ le => ((number_attained hb _).shrink le).number_le

theorem number_le_of_budget (hb : 1 ≤ b) (le : b ≤ d) (L : ℝ) :
    number d L ≤ number b L :=
  ((number_attained hb L).relax le).number_le

theorem area_le_number (hb : 1 ≤ b) (hL : 0 ≤ L) : L ^ 2 ≤ number b L :=
  (number_attained hb L).area hL

theorem number_le_grid (hb : 1 ≤ b) (hL : 0 < L) : number b L ≤ ⌈L⌉₊ ^ 2 :=
  ((CanCover.grid hb (Nat.ceil_pos.mpr hL)).shrink (Nat.le_ceil L)).number_le

theorem number_integer (hb : 1 ≤ b) {k : ℕ} (hk : 0 < k) : number b k = k ^ 2 := by
  apply le_antisymm (CanCover.grid hb hk).number_le
  exact_mod_cast area_le_number hb (Nat.cast_nonneg k)

theorem number_zero (hb : 1 ≤ b) : number b 0 = 1 := by
  apply le_antisymm _ ((number_attained hb 0).positive le_rfl)
  simpa using ((CanCover.grid hb (by decide : 0 < 1)).shrink (Nat.cast_nonneg 1)).number_le

theorem excess_nonneg (hb : 1 ≤ b) (hL : 0 ≤ L) : 0 ≤ excess b L :=
  sub_nonneg.mpr (area_le_number hb hL)

theorem excess_le_of_budget (hb : 1 ≤ b) (le : b ≤ d) (L : ℝ) :
    excess d L ≤ excess b L :=
  sub_le_sub (Nat.cast_le.mpr (number_le_of_budget hb le L)) le_rfl

theorem excess_le_grid (hb : 1 ≤ b) (hL : 0 < L) :
    excess b L ≤ (⌈L⌉₊ : ℝ) ^ 2 - L ^ 2 := by
  refine sub_le_sub ?_ le_rfl
  exact_mod_cast number_le_grid hb hL

@[simp] theorem excess_integer (hb : 1 ≤ b) {k : ℕ} (hk : 0 < k) : excess b k = 0 := by
  simp [excess, number_integer hb hk]

end SquarePacking.SquareCovering
