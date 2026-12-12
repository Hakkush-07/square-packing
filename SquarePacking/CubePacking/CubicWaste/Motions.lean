module

public import SquarePacking.CubePacking.CubicWaste.Regions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-! # Rigid motions and rectangular grids for cubic packings -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

variable {S T : Region} {r : ℝ}

private abbrev Motion := Euclidean 3 ≃ₗᵢ[ℝ] Euclidean 3

private def moved (A : Motion) (o : Point 3) (q : UnitCube 3) : UnitCube 3 where
  center := (A (WithLp.toLp 2 q.center)).ofLp + o
  orientation := q.orientation.trans A

private theorem coord_moved (A : Motion) (o p : Point 3) (q : UnitCube 3) :
    (moved A o q).coord p = q.coord (A.symm (WithLp.toLp 2 (p - o))).ofLp := by
  let v := WithLp.toLp 2 q.center
  have h : (WithLp.toLp 2 (p - (moved A o q).center) : Euclidean 3) =
      WithLp.toLp 2 (p - o) - A v := by
    ext i
    change p i - (A v i + o i) = p i - o i - A v i
    ring
  change (q.orientation.symm (A.symm (WithLp.toLp 2 (p - (moved A o q).center)))).ofLp =
    (q.orientation.symm (A.symm (WithLp.toLp 2 (p - o)) - v)).ofLp
  rw [h, map_sub, A.symm_apply_apply]

private theorem row_moved (A : Motion) (o : Point 3) (q : UnitCube 3) (i j : Fin 3) :
    (moved A o q).heightRow i j = A (q.orientation (WithLp.toLp 2 (Pi.single j 1))) i := by
  change _ = (moved A o q).frame.symm (Pi.single j 1) i
  simp [UnitCube.height_displacement, Pi.single_apply]

private theorem row (q : UnitCube 3) (i j : Fin 3) :
    q.heightRow i j = q.orientation (WithLp.toLp 2 (Pi.single j 1)) i := by
  change _ = q.frame.symm (Pi.single j 1) i
  simp [UnitCube.height_displacement, Pi.single_apply]

private theorem rigid (h : Fill S r) (A : Motion) (o : Point 3)
    (axis : ∀ q, Fits S q → Axial q → Axial (moved A o q))
    (hs : ∀ p : Euclidean 3, S (p 0) (p 1) (p 2) →
      T (A p 0 + o 0) (A p 1 + o 1) (A p 2 + o 2)) : Fill T r := by
  obtain ⟨ι, f, q, hr, hc, hd, ha⟩ := h
  refine ⟨ι, f, fun i => moved A o (q i), hr, ?_, ?_, fun i => axis _ (hc i) (ha i)⟩
  · intro i p hp
    rw [UnitCube.mem_closedTile, coord_moved, ← UnitCube.mem_closedTile] at hp
    have ha := hs (A.symm (WithLp.toLp 2 (p - o))) (hc i _ hp)
    rw [A.apply_symm_apply] at ha
    simpa using ha
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hp'
    rw [UnitCube.mem_openTile, coord_moved, ← UnitCube.mem_openTile] at hp hp'
    exact Set.disjoint_left.mp (hd hij) hp hp'

theorem Fill.shift (h : Fill S r) (a b c : ℝ)
    (hs : ∀ x y z, S x y z → T (x + a) (y + b) (z + c)) : Fill T r :=
  rigid h (.refl ℝ _) ![a, b, c] (fun _ _ ha => ha) fun _ => hs _ _ _

private def turn (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) : Motion :=
  LinearIsometry.toLinearIsometryEquiv
    ({ toFun := fun p => WithLp.toLp 2 ![p 0, c * p 1 - s * p 2, s * p 1 + c * p 2]
       map_add' := by
         intro p q
         ext i
         fin_cases i <;> simp <;> ring
       map_smul' := by
         intro a p
         ext i
         fin_cases i <;> simp <;> ring
       norm_map' := by
         intro p
         apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
         simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
         nlinarith only [congrArg (· * (p 1 ^ 2 + p 2 ^ 2)) hu]
    } : Euclidean 3 →ₗᵢ[ℝ] Euclidean 3) rfl

/-- A tile in a unit slice necessarily has an edge normal to that slice. -/
private theorem slice_axis {q : UnitCube 3} (hq : ∀ p ∈ q.closedTile, 0 ≤ p 0 ∧ p 0 ≤ 1) :
    ∃ j, |q.heightRow 0 j| = 1 := by
  obtain ⟨p, hp, he, _⟩ := q.exists_lowest_vertex 0
  have hr : q.center + q.center - p ∈ q.closedTile := by
    have h : q.coord (q.center + q.center - p) = -q.coord p := by
      simp only [UnitCube.coord, show q.center + q.center - p - q.center = -(p - q.center) by abel,
        map_neg]
    simpa only [UnitCube.mem_closedTile, h, Pi.neg_apply, abs_neg] using
      UnitCube.mem_closedTile.mp hp
  have hu := (hq _ hr).2
  change q.center 0 + q.center 0 - p 0 ≤ 1 at hu
  have hw : ∑ j, |q.heightRow 0 j| ≤ 1 := by linarith [(hq _ hp).1]
  by_contra! ha
  obtain ⟨j, hj⟩ := q.exists_axis_height 0
  have hlt : ∑ i, q.heightRow 0 i ^ 2 < ∑ i, |q.heightRow 0 i| := by
    apply sum_lt_sum
    · intro i _
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (q.abs_heightRow_le_one _ _)
    · refine ⟨j, mem_univ _, ?_⟩
      rw [← sq_abs, sq]
      exact mul_lt_of_lt_one_left (by norm_num at hj; linarith)
        ((q.abs_heightRow_le_one 0 j).lt_of_ne (ha j))
  rw [q.sum_sq_heightRow] at hlt
  exact hw.not_gt hlt

theorem Fill.tilt {Y Z : ℝ} (h : Fill (Box 1 Y Z) r) {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (b e : ℝ)
    (hs : ∀ x y z, Box 1 Y Z x y z → T x (c * y - s * z + b) (s * y + c * z + e)) : Fill T r := by
  refine rigid h (turn c s hu) ![0, b, e] ?_ fun p hp => ?_
  · intro q hq _
    obtain ⟨j, hj⟩ := slice_axis (q := q) fun p hp => ⟨(hq p hp).1, (hq p hp).2.1⟩
    refine ⟨0, j, ?_⟩
    rw [row_moved]
    rw [row] at hj
    exact hj
  change T (p 0 + 0) _ _
  rw [add_zero]
  exact hs _ _ _ hp

private def reflect : Motion :=
  LinearIsometry.toLinearIsometryEquiv
    ({ toFun := fun p => WithLp.toLp 2 ![p 0, p 1, -p 2]
       map_add' := by intro p q; ext i; fin_cases i <;> simp; ring
       map_smul' := by intro a p; ext i; fin_cases i <;> simp
       norm_map' := by
         intro p
         apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
         simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    } : Euclidean 3 →ₗᵢ[ℝ] Euclidean 3) rfl

theorem Fill.flipZ (h : Fill S r) (a : ℝ)
    (hs : ∀ x y z, S x y z → T x y (a - z)) : Fill T r := by
  refine rigid h reflect ![0, 0, a] ?_ fun p hp => ?_
  · rintro q _ ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rw [row_moved]
    rw [row] at hij
    fin_cases i
    · exact hij
    · exact hij
    · change |-(q.orientation (WithLp.toLp 2 (Pi.single j 1)) 2)| = 1
      rwa [abs_neg]
  change T (p 0 + 0) (p 1 + 0) (-p 2 + a)
  rw [add_zero, add_zero, add_comm, ← sub_eq_add_neg]
  exact hs _ _ _ hp

private theorem perm (h : Fill S r) (e : Equiv.Perm (Fin 3))
    (hs : ∀ p : Euclidean 3, S (p 0) (p 1) (p 2) → T (p (e 0)) (p (e 1)) (p (e 2))) :
    Fill T r := by
  refine rigid h (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm) 0 ?_ fun p hp => ?_
  · rintro q _ ⟨i, j, hij⟩
    refine ⟨e.symm i, j, ?_⟩
    rw [row_moved]
    rw [row] at hij
    simpa [Equiv.piCongrLeft'_apply] using hij
  simpa [Equiv.piCongrLeft'_apply] using hs p hp

theorem Fill.swapXY (h : Fill S r) (hs : ∀ x y z, S x y z → T y x z) : Fill T r := by
  apply perm h (Equiv.swap 0 1)
  intro p hp
  simpa [Equiv.swap_apply_def] using hs _ _ _ hp

theorem Fill.swapYZ (h : Fill S r) (hs : ∀ x y z, S x y z → T x z y) : Fill T r := by
  apply perm h (Equiv.swap 1 2)
  intro p hp
  simpa [Equiv.swap_apply_def] using hs _ _ _ hp

theorem Fill.cycle (h : Fill S r) (hs : ∀ x y z, S x y z → T z x y) : Fill T r :=
  by
    apply perm h ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
    intro p hp
    exact hs _ _ _ hp

private theorem unit : Fill (Box 1 1 1) 1 := by
  let q : UnitCube 3 := ⟨fun _ => 1 / 2, LinearIsometryEquiv.refl ℝ _⟩
  refine ⟨Unit, inferInstance, fun _ => q, by simp, ?_,
    fun _ _ h => (h (Subsingleton.elim ..)).elim, fun _ => ⟨0, 0, ?_⟩⟩
  case refine_2 =>
    change |(Pi.single 0 1 : Point 3) 0| = 1
    simp
  intro _ p hp
  have h (i) : |p i - 1 / 2| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hp i
  have hb (i) : 0 ≤ p i ∧ p i ≤ 1 := by
    constructor <;> linarith only [(abs_le.mp (h i)).1, (abs_le.mp (h i)).2]
  exact ⟨(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2⟩

theorem stack {Y Z : ℝ} (n : ℕ) (h : Fill (Box 1 Y Z) r) :
    Fill (Box n Y Z) (n * r) := by
  have hs : (∑ _i ∈ range n, r) = n * r := by simp
  rw [← hs]
  apply slices cutX (fun i => (i : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  intro i hi
  have he : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  apply h.shift i 0 0
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  simp only [Box, add_zero, Nat.cast_add, Nat.cast_one]
  have hi' : (0 : ℝ) ≤ i := by positivity
  exact ⟨⟨by linarith, by linarith, hy, hy', hz, hz'⟩, by linarith, by linarith⟩

theorem grid (X Y Z : ℕ) : Fill (Box X Y Z) ((X : ℝ) * Y * Z) := by
  have hZ : Fill (Box 1 Z 1) (Z : ℝ) := by
    have h : Fill (Box Z 1 1) (Z : ℝ) := by simpa using stack Z unit
    exact h.swapXY fun _ _ _ p => ⟨p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2⟩
  have hY := stack Y hZ
  have h : Fill (Box 1 Y Z) ((Y : ℝ) * Z) := hY.cycle fun _ _ _ p =>
    ⟨p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩
  rw [mul_assoc]
  exact stack X h

end SquarePacking.HypercubePacking.CubicWaste
