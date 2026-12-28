module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridWalls
import Mathlib.Tactic.Linarith

/-! # A cover for arbitrary padded sets outside two variable wall margins -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

/-- All heights and spacings are read at the same abscissa. The
spacing need not be proportional to the duration of the step. -/
structure Fits (G : TransverseFlow w r) (L A H W D : ℝ) (k N : ℕ)
    (c : ℕ → ℝ) : Prop where
  positive : 0 < W
  long : 2 * W ≤ L
  speed : 0 ≤ A
  tall : 1 ≤ H
  pad : A * (2 * W) ≤ H
  distance : 2 ≤ D
  apart : 2 * H < k * D
  order : Monotone c ∨ Antitone c
  depth : ∀ t ∈ Icc 0 L, ∀ i ≤ N, G.position t (c i) ∈ Icc 0 L
  space : ∀ t ∈ Icc 0 L, ∀ i < N, D ≤ height G (c i) (c (i + 1)) t
  room : ∀ t ∈ Icc 0 L, ∀ i < N, 4 * margin G A H (c i) (c (i + 1)) t + 3 ≤ W

/-- The two walls impose separate margins for each transition. -/
def Interior (G : TransverseFlow w r) (L A H a b : ℝ) :=
  Icc (edge G A H a b 0) (L - edge G A H a b L)

theorem Fits.cover (grid : Fits G L A H W D k N c)
    (pair : TransversePair F G) (tilt : 4 * |γ| ≤ A) (slow : ∀ z, |v z| ≤ A)
    {X : ℕ → Set ℝ} (mx : ∀ i < N, MeasurableSet (X i))
    (inside : ∀ i < N, X i ⊆ Interior G L A H (c i) (c (i + 1))) :
    FlightCover F G L γ (4 * ((k : ℝ) + 1)) (Finset.range N) c (fun i => c (i + 1)) X := by
  have gw (z) : |w z| ≤ A := by simpa only [pair.normal,abs_neg] using slow z.swap
  let J := Finset.range (⌊L / W⌋₊ + 1)
  let e := fun j : ℕ => j * W
  let m := fun j i => margin G A H (c i) (c (i + 1)) (e j)
  let Y := fun j i => X i ∩ Icc (e j) (e j + W)
  have pw := grid.positive
  have hl : 0 ≤ L := by linarith [grid.long]
  have nh : 0 ≤ H := zero_le_one.trans grid.tall
  have na := grid.speed
  have good (j) (hj : j ∈ J) : e j ∈ Icc 0 L := by
    refine ⟨by unfold e; positivity,(le_div_iff₀ pw).mp ?_⟩
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
      (Nat.floor_le (div_nonneg hl pw.le))
  have board (i) (hi : i < N) (x) (hx : x ∈ X i) : x ∈ Icc 0 L := by
    have ok := inside i hi hx
    have pos (t) : 0 ≤ edge G A H (c i) (c (i + 1)) t := by
      unfold edge height
      positivity
    exact ⟨(pos 0).trans ok.1,ok.2.trans (sub_le_self _ (pos L))⟩
  refine family pw (by linarith [grid.distance] : 0 ≤ D) grid.apart grid.order J
    (fun j hj => grid.space (e j) (good _ hj)) (fun j i => left W (m j i) (e j))
    (fun j i => right L W (m j i) (e j)) m Y X ?_ ?_
  · intro i hi x hx
    obtain ⟨nx,xl⟩ := board i hi x hx
    refine ⟨⌊x / W⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right xl pw.le))),hx,
      (le_div_iff₀ pw).mp (Nat.floor_le (div_nonneg nx pw.le)),?_⟩
    unfold e
    linarith [(div_lt_iff₀ pw).mp (Nat.lt_floor_add_one (x / W))]
  intro j hj i hi u l h Q
  have ej := good j hj
  have first : u i ∈ Icc 0 L := grid.depth (e j) ej i hi.le
  have last : u (i + 1) ∈ Icc 0 L := grid.depth (e j) ej _ hi
  have eq : max (u i) (u (i + 1)) - min (u i) (u (i + 1)) =
      height G (c i) (c (i + 1)) (e j) := by
    exact max_sub_min_eq_abs ..
  have low : l ≤ min (u i) (u (i + 1)) :=
    max_le (le_min first.1 last.1) (sub_le_self _ nh)
  have up : max (u i) (u (i + 1)) ≤ h :=
    le_min (max_le first.2 last.2) (le_add_of_nonneg_right nh)
  have length : l + 2 ≤ h := by linarith only [low,up,eq,grid.space _ ej i hi,grid.distance]
  have bound : h - l ≤ height G (c i) (c (i + 1)) (e j) + 2 * H := by
    have ll : min (u i) (u (i + 1)) - H ≤ l := le_max_right ..
    have hh : h ≤ max (u i) (u (i + 1)) + H := min_le_right ..
    linarith only [ll,hh,eq]
  have size : 4 * m j i + 3 ≤ W := grid.room _ ej i hi
  have near (x) (hx : x ∈ Y j i) := within (a := c i) (b := c (i + 1)) (e := e j)
    pair na slow pw grid.pad (show m j i ≤ W / 2 by linarith)
    (show |x - e j| ≤ W from abs_le.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩)
  have sides (z) (hz : z ∈ Q) :
      z.1 ∈ Icc 0 L ∧ z.1 ∈ Icc (j * W - W) (j * W + 2 * W) := by
    have low : max 0 (j * W - W) ≤ z.1 := by
      simpa only [left,e,add_sub_cancel_right] using hz.1.1
    have up : z.1 ≤ min L (j * W + 2 * W) := by
      simpa only [right,e,sub_add_cancel] using hz.1.2
    exact ⟨⟨(max_le_iff.mp low).1,(le_min_iff.mp up).1⟩,
      (max_le_iff.mp low).2,(le_min_iff.mp up).2⟩
  have enter (x) (hx : x ∈ Y j i) :=
    inner (a := c i) (b := c (i + 1)) na gw grid.pad hx.2 (board i hi x hx.1) size
      (inside i hi hx.1).1 (le_sub_comm.mp (inside i hi hx.1).2)
  refine ⟨length,?_,horizontal_room ej pw grid.long size,?_,
    fun z hz => (sides z hz).2,(mx i hi).inter measurableSet_Icc,fun _ hx => enter _ hx,?_,?_⟩
  · exact mul_le_mul tilt bound (by linarith) na
  · intro z hz
    exact ⟨(sides z hz).1,(le_max_left ..).trans hz.2.1,hz.2.2.trans (min_le_left ..)⟩
  · intro x hx
    have dist : |G.position x (c i) - u i| ≤ H := (near x hx).2.1
    have stay := grid.depth x (board i hi x hx.1) i hi.le
    exact ⟨max_le stay.1 (by linarith only [(abs_le.mp dist).1,min_le_left (u i) (u (i + 1))]),
      le_min stay.2 (by linarith only [(abs_le.mp dist).2,le_max_left (u i) (u (i + 1))])⟩
  intro x hx
  have dist : |G.position (carryX F G (c i) (c (i + 1)) x) (c (i + 1)) - u (i + 1)| ≤ H :=
    (near x hx).2.2
  have move : |carryX F G (c i) (c (i + 1)) x - x| ≤ m j i := (near x hx).1
  have start : 2 * m j i ≤ x ∧ x ≤ L - 2 * m j i := by
    obtain ⟨xl,xr⟩ := enter x hx
    change left W (m j i) (e j) + m j i ≤ x at xl
    change x ≤ right L W (m j i) (e j) - m j i at xr
    unfold left at xl
    unfold right at xr
    exact ⟨by linarith only [xl,le_max_left (0 : ℝ) (e j - W)],
      by linarith only [xr,min_le_left L (e j + 2 * W)]⟩
  have stop : carryX F G (c i) (c (i + 1)) x ∈ Icc 0 L :=
    ⟨by linarith only [start.1,(abs_le.mp move).1,(abs_le.mp move).2],
      by linarith only [start.2,(abs_le.mp move).1,(abs_le.mp move).2]⟩
  have stay := grid.depth _ stop (i + 1) hi
  exact ⟨max_le stay.1 (by linarith only [(abs_le.mp dist).1,min_le_right (u i) (u (i + 1))]),
    le_min stay.2 (by linarith only [(abs_le.mp dist).2,le_max_right (u i) (u (i + 1))])⟩

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
