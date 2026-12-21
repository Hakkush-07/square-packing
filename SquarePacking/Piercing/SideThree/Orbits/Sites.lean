module

public import SquarePacking.Piercing.SideThree.Orbits.Copies
public import SquarePacking.Piercing.SideThree.Orbits.Face
import Mathlib.Tactic.Linarith

/-! # Local counts on faces, edges and corners

For a specified order of three nonnegative coordinates, count the
eight independent choices of signs. A boundary sign is counted only
if it survives the infinitesimal displacement.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

open Prism

def gap (x : ℝ) : Prop := 0.5005 < x ∧ x < 0.9995

instance (x : ℝ) : Decidable (gap x) := by unfold gap; infer_instance

theorem oct_first {P : Test} (x y z : ℝ) (hx : 0 ≤ x)
    (pos : ∀ u v w, P u v w → 0 < u) : oct P x y z = four P x y z := by
  have miss (v w : ℝ) : ¬ P (-x) v w := fun h => (neg_nonpos.mpr hx).not_gt (pos _ _ _ h)
  simp only [oct, four, pair, hit, miss, ite_false, add_zero]

theorem oct_both {P : Test} (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (pos : ∀ u v w, P u v w → 0 < u ∧ 0 < v) : oct P x y z = pair P x y z := by
  have miss (w : ℝ) : ¬ P x (-y) w := fun h => (neg_nonpos.mpr hy).not_gt (pos _ _ _ h).2
  rw [oct_first x y z hx (fun _ _ _ h => (pos _ _ _ h).1)]
  simp only [four, pair, hit, miss, ite_false, add_zero]

def corner : Test := fun x y z => Box (1 / 2) (x - 1) (y - 1) (z - 1)

theorem corner_cube : Attains 1 fun x y z => hit (corner x y z) := by
  apply fixed (model_box.shift 1 1 1)
  rintro x y z ⟨ha, hb, hc⟩
  have := abs_le.mp ha
  have := abs_le.mp hb
  have := abs_le.mp hc
  simp only [Box, abs_le]
  grind

def cornerBound (x y z : ℝ) := hit (1 / 2 ≤ x ∧ 1 / 2 ≤ y ∧ 1 / 2 ≤ z)

theorem corner_count {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    oct corner x y z ≤ cornerBound x y z := by
  have high (u v w : ℝ) (h : corner u v w) : 1 / 2 ≤ u ∧ 1 / 2 ≤ v ∧ 1 / 2 ≤ w := by
    simp only [corner, Box, abs_le] at h
    grind
  rw [oct_both x y z hx hy (fun u v w hv => by have := high u v w hv; constructor <;> linarith)]
  have miss : ¬corner x y (-z) := fun e => by linarith [(high _ _ _ e).2.2]
  unfold pair
  rw [show hit (corner x y (-z)) = 0 by simp [hit, miss], add_zero]
  exact hit_mono (high x y z)

def edgeBound (x y z : ℝ) : ℕ :=
  if x < 1 / 2 ∨ y < 1 / 2 ∨ 1 / 2 < z then 0
  else if z = 1 / 2 then if x = 1 / 2 then 0 else 1
  else 2

theorem edge_count {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    oct edgeLimit x y z ≤ edgeBound x y z := by
  rw [oct_both x y z hx hy (fun _ _ _ h => by
    obtain ⟨a, b, _⟩ := h
    constructor <;> linarith)]
  simp only [edgeBound, pair, hit, edgeLimit, abs_neg, abs_of_nonneg hz]
  grind

def faceBound (x y z : ℝ) : ℕ :=
  if x < 1 / 2 ∨ 1 / 2 < y ∨ 1 / 2 < z ∨ z = 1 / 2 ∧ x = 1 / 2 then 0
  else if y = 1 / 2 ∧ z = 1 / 2 then if gap x then 0 else 1
  else if y = 1 / 2 ∨ z = 1 / 2 then 2
  else 4

private theorem signs_y {x y z : ℝ} (hy : y = 1 / 2) :
    hit (faceLimit x y z) + hit (faceLimit x (-y) z) ≤ 1 := by
  simp only [hit, faceLimit, Allows]
  grind

private theorem signs_z {x y z : ℝ} (hz : z = 1 / 2) : pair faceLimit x y z ≤ 1 := by
  simp only [pair, hit, faceLimit, Allows]
  grind

private theorem boundary (x : ℝ) :
    four faceLimit x (1 / 2) (1 / 2) ≤ if 0.5005 < x ∧ x < 0.9995 then 0 else 1 := by
  norm_num [four, pair, hit, faceLimit, Allows]
  split_ifs <;> first | decide | exfalso; push Not at *; grind

theorem face_count {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    oct faceLimit x y z ≤ faceBound x y z := by
  rw [oct_first x y z hx (fun _ _ _ h => lt_of_lt_of_le (by norm_num) h.1)]
  unfold faceBound
  split
  · next bad =>
      have miss (u v : ℝ) (hu : |u| = y) (hv : |v| = z) : ¬faceLimit x u v := by
        rintro ⟨a, b, c, e, _, f⟩
        rcases bad with r | r | r | ⟨r, r'⟩
        · exact r.not_ge a
        · linarith
        · linarith
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp (hv.trans r) with he | he
        · exact e r' he
        have lo := (abs_le.mp b).1
        rcases f.2 he with j | j <;> linarith
      have u := abs_of_nonneg hy
      have v := abs_of_nonneg hz
      simp [four, pair, hit, miss y z u v, miss y (-z) u ((abs_neg _).trans v),
        miss (-y) z ((abs_neg _).trans u) v,
        miss (-y) (-z) ((abs_neg _).trans u) ((abs_neg _).trans v)]
  split
  · next he =>
      obtain ⟨rfl, rfl⟩ := he
      simpa only [gap] using boundary x
  split
  · next he =>
      rcases he with h | h
      · have p := signs_y (x := x) (z := z) h
        have n := signs_y (x := x) (z := -z) h
        unfold four pair
        omega
      · exact Nat.add_le_add (signs_z h) (signs_z h)
  · simp only [four, pair, hit]
    split_ifs <;> decide

end SquarePacking.Piercing.SideThree.Orbits.Motion
