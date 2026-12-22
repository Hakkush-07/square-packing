module

public import SquarePacking.WastedSpace.CompressionAngles.Regions
public import SquarePacking.WastedSpace.CompressionAngles.Wall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Turning the three packed walls into place -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- A clockwise quarter turn preserves the signed angle modulo π/2. -/
theorem clockwise {A : Set ℝ} {U V : Set Point} {b : ℝ} (h : Fits A U b) (x y : ℝ)
    (move : ∀ z ∈ U, (x + z.2, y - z.1) ∈ V) : Fits A V b := by
  have a : Fits A ((fun z : Point => (-z.2, z.1)) '' U) b :=
    h.turn 0 0 fun z hz => by simpa using mem_image_of_mem (fun z : Point => (-z.2, z.1)) hz
  apply a.halfTurn x y
  rintro _ ⟨z, hz, rfl⟩
  simpa using move z hz

theorem allow_more {A B : Set ℝ} {U : Set Point} {b : ℝ} (sub : A ⊆ B)
    (h : Fits A U b) : Fits B U b := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := h
  exact ⟨n, f, hn, fun i => sub (ha i), hu, hd, hc⟩

namespace Cut

variable {e : End} (g : Cut e)

def leftWidth (e : End) := e.cut 0 - e.p * e.W
def topWidth := e.h - e.cut e.I + e.p * g.N
def areaLeft (e : End) := leftWidth e * e.W + e.p * e.W ^ 2 / 2
def areaLower := (e.h - g.F) * g.N + g.u * g.N ^ 2 / 2
def areaUpper := g.topWidth * ((e.W : ℝ) - g.N) + e.p * ((e.W : ℝ) - g.N) ^ 2 / 2
def wallArea := areaLeft e + (g.areaLower + g.areaUpper)

structure Limits (q : ℝ) : Prop where
  large : 10000 ≤ q
  scale : (e.W : ℝ) = 4 * q ^ 4
  pl : 19 / 10 ≤ e.p * q ^ 2
  pu : e.p * q ^ 2 ≤ 3
  gap : (e.p - g.u) * q ^ 3 ≤ 6 / 5
  left : leftWidth e ∈ Icc (2 * q ^ 2) (64 * q ^ 2)
  lower : e.h - g.F ∈ Icc (2 * q ^ 2) (64 * q ^ 2)
  upper : g.topWidth ∈ Icc (2 * q ^ 2) (64 * q ^ 2)

/-- The coordinate exchange at the end cancels the wall reflection.
Thus the placements use only quarter turns, with no extra signed angle. -/
theorem walls_fit {q : ℝ} (bounds : g.Limits q) {A : Set ℝ} (az : 0 ∈ A)
    (aa : e.α ∈ A) (ab : Real.arccos (1 - e.p) ∈ A) :
    Fits A g.walls (g.wallArea - 3000 * q ^ 3) := by
  have place (ν X H : ℝ) (le : ν ≤ e.p) (gap : (e.p - ν) * q ^ 3 ≤ 6 / 5)
      (wide : X ∈ Icc (2 * q ^ 2) (64 * q ^ 2)) (lo : 0 ≤ H) (hi : H ≤ e.W) :
      Fits A {z | 0 < z.1 ∧ z.1 < X + ν * z.2 ∧ 0 < z.2 ∧ z.2 < H}
        (X * H + ν * H ^ 2 / 2 - 1000 * q ^ 3) := by
    apply allow_more (A := {0, e.α, Real.arccos (1 - e.p)})
    · intro θ h
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl
      · exact az
      · exact aa
      · exact ab
    · exact wall_uniform bounds.large (e.cos.symm ▸ e.cp)
        (by rw [e.sin, e.cos, neg_mul, e.pc]) bounds.pl bounds.pu le gap
        wide.1 wide.2 lo (hi.trans_eq bounds.scale)
  have le : (g.N : ℝ) ≤ e.W := Nat.cast_le.mpr g.nle
  have a : Fits A (left e) (areaLeft e - 1000 * q ^ 3) := by
    apply (place _ _ _ le_rfl (by norm_num) bounds.left (Nat.cast_nonneg _) le_rfl).turn e.W 0
    rintro z ⟨x, u, y, v⟩
    simp only [left, mem_ofPred_eq, zero_add]
    unfold leftWidth at u
    exact ⟨by linarith, by linarith, x, by linarith⟩
  have b : Fits A g.lower (g.areaLower - 1000 * q ^ 3) := by
    apply clockwise (place _ _ _ g.le bounds.gap bounds.lower (Nat.cast_nonneg _) le) 0 e.h
    rintro z ⟨x, u, y, v⟩
    simp only [lower, mem_ofPred_eq, zero_add]
    exact ⟨y, v, by linarith, by linarith⟩
  have c : Fits A g.upper (g.areaUpper - 1000 * q ^ 3) := by
    apply clockwise (place _ _ _ le_rfl (by norm_num) bounds.upper
      (sub_nonneg.mpr le) (sub_le_self _ (Nat.cast_nonneg _))) g.N e.h
    rintro z ⟨x, u, y, v⟩
    simp only [upper, mem_ofPred_eq]
    unfold topWidth at u
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have right := b.add c (T := g.lower ∪ g.upper) subset_union_left subset_union_right
    (fun _ i j => (not_lt.mpr i.2.1.le) j.1)
  apply (a.add right subset_union_left subset_union_right g.split_walls).lower
  unfold wallArea
  linarith

end Cut

end SquarePacking.WastedSpace.CompressionAngles
