module

public import SquarePacking.Piercing.SideThree.Orbits.Centre
public import SquarePacking.Piercing.SideThree.Orbits.Sections

/-! # The incidence table for the moving cubes

Bounds on signed copies depend only on the sorted absolute coordinates.
At X > Y = Z = 1/2 the open gap distinguishes the two possible rows.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

open Prism

def bound (x y z : ℝ) : Family → ℕ :=
  Family.columns (centreBound x y z) (cornerBound x y z)
    (total faceBound x y z) (total edgeBound x y z)
    (total (straight diamond) x y z) (total (straight tilted) x y z)

private theorem total_le {A B : Count} {x y z : ℝ}
    (le : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → A u v w ≤ B u v w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : total A x y z ≤ total B x y z :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (le _ _ _ hx hy hz) (le _ _ _ hx hz hy))
    (Nat.add_le_add (le _ _ _ hy hx hz) (le _ _ _ hy hz hx)))
    (Nat.add_le_add (le _ _ _ hz hx hy) (le _ _ _ hz hy hx))

private theorem by_section {D : ℝ → ℝ → Prop} (a : Section D) :
    Attains 48 fun x y z => total (straight D) |x| |y| |z| :=
  (orbit a.cube).mono fun _ _ _ => total_le (fun _ _ _ u v _ => a.bound u v)
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

/-- A single bound works for both constructions. The second prism family
is empty for the first construction. -/
theorem attain (m : Construction) (f : Family) :
    Attains (copies m f) fun x y z => bound |x| |y| |z| f := by
  have centreC : Attains 64 fun x y z => centreBound |x| |y| |z| := by
    have a := (centre_spec 1 (by norm_num)).repeat 32
    have b := (centre_spec (-1) (by norm_num)).repeat 32
    exact (a.add b).mono fun x y z => by simpa only [mul_add] using centre_count x y z
  have cornerC : Attains 8 fun x y z => cornerBound |x| |y| |z| :=
    (signs corner_cube).mono fun _ _ _ => corner_count (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have faceC : Attains 48 fun x y z => total faceBound |x| |y| |z| :=
    (orbit face_spec.single).mono fun _ _ _ =>
      total_le (fun _ _ _ u v w => face_count u v w) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have edgeC : Attains 48 fun x y z => total edgeBound |x| |y| |z| :=
    (orbit edge_spec.single).mono fun _ _ _ =>
      total_le (fun _ _ _ u v w => edge_count u v w) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  cases f with
  | centre => cases m <;> exact centreC
  | corner => cases m <;> exact cornerC
  | face => cases m <;> exact faceC
  | edge => cases m <;> exact edgeC
  | diamond => cases m <;> exact by_section diamond_section
  | tilted =>
    cases m with
    | twoPrisms => exact by_section tilted_section
    | onePrism =>
      change Attains 0 _
      exact ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,
        .of_forall fun _ i => Fin.elim0 i, fun _ _ _ => .of_forall fun _ => by simp⟩

private theorem total_xy (A : Count) (x y z : ℝ) : total A x y z = total A y x z := by
  unfold total
  ac_rfl

private theorem total_yz (A : Count) (x y z : ℝ) : total A x y z = total A x z y := by
  unfold total
  ac_rfl

private theorem bound_xy (x y z : ℝ) : bound x y z = bound y x z := by
  have cc : centreBound x y z = centreBound y x z := by unfold centreBound; ac_rfl
  have co : cornerBound x y z = cornerBound y x z := by simp only [cornerBound, and_left_comm]
  simp only [bound, cc, co, total_xy _ x y z]

private theorem bound_yz (x y z : ℝ) : bound x y z = bound x z y := by
  have cc : centreBound x y z = centreBound x z y := by unfold centreBound; ac_rfl
  have co : cornerBound x y z = cornerBound x z y := by simp only [cornerBound, and_comm]
  simp only [bound, cc, co, total_yz _ x y z]

private theorem sorted (x y z : ℝ) : ∃ X Y Z, Y ≤ X ∧ Z ≤ Y ∧ bound x y z = bound X Y Z := by
  rcases le_total y x with a | a
  · rcases le_total z y with b | b
    · exact ⟨_, _, _, a, b, rfl⟩
    rcases le_total z x with c | c
    · exact ⟨_, _, _, c, b, bound_yz ..⟩
    · exact ⟨_, _, _, c, a, (bound_yz ..).trans (bound_xy ..)⟩
  · rcases le_total z x with b | b
    · exact ⟨_, _, _, a, b, bound_xy ..⟩
    rcases le_total z y with c | c
    · exact ⟨_, _, _, c, b, (bound_xy ..).trans (bound_yz ..)⟩
    · exact ⟨_, _, _, c, a, (bound_xy ..).trans ((bound_yz ..).trans (bound_xy ..))⟩

def BasicRow (x y z : ℝ) (r : Region) : Prop :=
  centreBound x y z ≤ r.bounds .centre ∧ cornerBound x y z ≤ r.bounds .corner ∧
  total faceBound x y z ≤ r.bounds .face ∧ total edgeBound x y z ≤ r.bounds .edge

-- Evaluate the four non-prism columns under the inequalities for each row.
local macro "count_sites" : tactic =>
  `(tactic| (simp only [BasicRow, Region.bounds, Family.columns, centreBound, cornerBound,
    hit, total, faceBound, edgeBound]; grind))

private theorem low {x y z : ℝ} (a : y ≤ x) (b : z ≤ y) (c : x < 1 / 2) :
    BasicRow x y z .inside := by
  count_sites

private theorem one {x y z : ℝ} (b : z ≤ y) (c : 1 / 2 ≤ x) (d : y < 1 / 2) :
    BasicRow x y z .oneOuter := by
  count_sites

private theorem two {x y z : ℝ} (a : y ≤ x) (c : 1 / 2 ≤ y) (d : z < 1 / 2) :
    BasicRow x y z .twoOuter := by
  count_sites

private theorem above {x y : ℝ} (a : y ≤ x) (b : 1 / 2 < y) :
    BasicRow x y (1 / 2) .twoAbove := by
  count_sites

private theorem high {x y z : ℝ} (a : y ≤ x) (b : z ≤ y) (d : 1 / 2 < z) :
    BasicRow x y z .threeAbove := by
  count_sites

private theorem without {x : ℝ} (a : 1 / 2 < x) :
    BasicRow x (1 / 2) (1 / 2) .faceOnly := by
  count_sites

private theorem withPrism {x : ℝ} (a : 1 / 2 < x) (b : gap x) :
    BasicRow x (1 / 2) (1 / 2) .prismOnly := by
  count_sites

private theorem vertex :
    BasicRow (1 / 2) (1 / 2) (1 / 2) .vertex := by
  count_sites

private theorem rows {x y z : ℝ} {r : Region} (h : BasicRow x y z r)
    (p : ∀ D, Section D → total (straight D) x y z ≤ r.bounds .diamond) :
    ∀ f, bound x y z f ≤ r.bounds f := by
  have same : r.bounds .tilted = r.bounds .diamond := by cases r <;> rfl
  rintro (_|_|_|_|_|_)
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
  · exact p _ diamond_section
  · rw [same]
    exact p _ tilted_section

private theorem ordinary {x y z : ℝ} {r : Region} (h : BasicRow x y z r)
    (ne : r ≠ .twoAbove) (m : Construction)
    (p : ∀ D, Section D → total (straight D) x y z ≤ r.bounds .diamond) :
    FitsRegion m (bound x y z) :=
  ⟨r, rows h p, fun _ eq => (ne eq).elim⟩

private theorem on_edge {x : ℝ} (a : 1 / 2 ≤ x) {D : ℝ → ℝ → Prop} (e : Section D) :
    total (straight D) x (1 / 2) (1 / 2) =
      tests D x (1 / 2) + tests D x (1 / 2) := by
  rw [straight_total, ite_eq_left a, e.outside le_rfl (by norm_num [gap])]
  simp

private theorem on_wall {x y : ℝ} (a : y ≤ x) (b : 1 / 2 < y) (D : ℝ → ℝ → Prop) :
    total (straight D) x y (1 / 2) = pairTests D x y := by
  rw [straight_total, ite_eq_left (b.le.trans a), ite_eq_left b.le, ite_eq_left le_rfl]
  unfold pairTests
  ac_rfl

private theorem sorted_table (m : Construction) {x y z : ℝ} (a : y ≤ x) (b : z ≤ y) :
    FitsRegion m (bound x y z) := by
  rcases lt_or_ge x (1 / 2) with hx | hx
  · apply ordinary (low a b hx) (by decide)
    intro D _
    rw [straight_total, ite_eq_right hx.not_ge, ite_eq_right (a.trans_lt hx).not_ge,
      ite_eq_right (b.trans_lt (a.trans_lt hx)).not_ge]
    exact Nat.zero_le _
  rcases lt_or_ge y (1 / 2) with hy | hy
  · apply ordinary (one b hx hy) (by decide)
    intro D e
    rw [straight_total, ite_eq_left hx, ite_eq_right hy.not_ge, ite_eq_right (b.trans_lt hy).not_ge]
    exact e.two b
  rcases lt_trichotomy z (1 / 2) with hz | rfl | hz
  · apply ordinary (two a hy hz) (by decide)
    intro D e
    rw [straight_total, ite_eq_left hx, ite_eq_left hy, ite_eq_right hz.not_ge]
    exact Nat.add_le_add (e.two b) (e.two (b.trans a))
  · rcases hy.eq_or_lt with rfl | lt
    · rcases hx.eq_or_lt with rfl | lt
      · apply ordinary vertex (by decide)
        intro D e
        rw [on_edge le_rfl e, e.outside le_rfl (by norm_num [gap])]
        exact Nat.zero_le _
      by_cases inside : gap x
      · apply ordinary (withPrism lt inside) (by decide)
        intro D e
        rw [on_edge hx e]
        exact Nat.add_le_add (e.two hx) (e.two hx)
      · apply ordinary (without lt) (by decide)
        intro D e
        rw [on_edge hx e, e.outside hx inside]
        exact Nat.zero_le _
    · refine ⟨.twoAbove, rows (above a lt) ?_, fun _ _ => ⟨x, y, a, lt, ?_, ?_⟩⟩
      · intro D e
        rw [on_wall a lt]
        exact Nat.add_le_add (Nat.add_le_add (e.two a) (e.two hx)) (e.two hy)
      · exact (on_wall a lt _).le
      · exact (on_wall a lt _).le
  · apply ordinary (high a b hz) (by decide)
    intro D e
    rw [straight_total, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz.le]
    exact Nat.add_le_add (Nat.add_le_add (e.two b) (e.two (b.trans a))) (e.two a)

theorem table (m : Construction) (x y z : ℝ) : FitsRegion m (bound x y z) := by
  obtain ⟨X, Y, Z, a, b, e⟩ := sorted x y z
  rw [e]
  exact sorted_table m a b

end SquarePacking.Piercing.SideThree.Orbits.Motion
