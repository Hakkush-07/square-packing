module

public import SquarePacking.CubePacking.SideThree.Motion

/-! # Coordinates at an edge midpoint and reduction to two local paths -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Normalized

open TwentyTwo

/-- A cube described in coordinates relative to the midpoint of the edge. -/
def tile (R : Mat) (c : Point3) : Set Point3 :=
  {p | Inside R (p 0 - c 0) (p 1 - c 1) (p 2 - c 2)}

def bottom : Set Point3 :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) (11 / 40) ∧ p 1 ∈ Set.Icc (0 : ℝ) (11 / 40) ∧
    p 2 = -(1 / 2)}

def bounds (R : Mat) (c : Point3) : Prop :=
  IsFrame R ∧ c 0 ∈ Set.Icc (-(1 / 10 : ℝ)) (margin R 0) ∧
    c 1 ∈ Set.Icc (-(1 / 10 : ℝ)) (margin R 1) ∧ |c 2| ≤ 1 / 2 ∧
    ![1 / 10, 1 / 10, 1 / 2] ∈ tile R c

variable (s : View) (v : Vertex) {i j : Direction} (ne : i ≠ j)
include ne in
theorem distinct : third i j ≠ i ∧ third i j ≠ j ∧ third i (third i j) = j := by
  decide +revert +kernel

/-- In the motion chart the axes are the remaining direction, j, i. -/
def axes (ne : i ≠ j) : Equiv.Perm Direction :=
  Equiv.ofBijective (fun k => permute s (![third i j, j, i] k)) (by
    apply Function.Injective.bijective_of_finite
    intro k l h
    exact (show ∀ i j : Direction, i ≠ j → Function.Injective
      (fun k : Direction => ![third i j, j, i] k) by
        unfold Function.Injective
        decide +kernel) i j ne (permute_injective s h))

def coords (ne : i ≠ j) (p : Point3) : Point3 := fun k =>
  radial (cornerAt s v) p (axes s ne k) - ![1 / 2, 1 / 2, 0] k

def frame (ne : i ≠ j) (q : UnitCube) : Mat :=
  signedRows q.heightRow (axes s ne) (sign (cornerAt s v))

theorem membership (q : UnitCube) (p : Point3) :
    coords s v ne p ∈ tile (frame s v ne q) (coords s v ne q.center) ↔ p ∈ q.closedTile := by
  rw [← inside_iff_mem]
  apply forall_congr'
  intro l
  have e : (∑ k, frame s v ne q k l * (coords s v ne p k - coords s v ne q.center k)) =
      ∑ k, q.heightRow k l * (p k - q.center k) := by
    rw [← Equiv.sum_comp (axes s ne) (fun k => q.heightRow k l * (p k - q.center k))]
    apply Finset.sum_congr rfl
    intro k _
    unfold frame signedRows coords radial sign
    split <;> ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e
  exact iff_of_eq (congrArg (fun a => |a| ≤ (1 / 2 : ℝ)) e)

private theorem radial_path (x y k : Direction) (h : ℝ) :
    radial (cornerAt s v) (path s v x y h) (permute s k) =
      1 / 2 + if k = x then 0 else if k = y then 2 / 25 + h / 5 else h := by
  simp only [radial, path, sign, (permute_injective s).eq_iff]
  split_ifs <;> ring

theorem paths (h : ℝ) :
    coords s v ne (path s v i j h) = ![h, 2 / 25 + h / 5, 1 / 2] ∧
    coords s v ne (path s v j (third i j) h) = ![2 / 25 + h / 5, 0, 1 / 2 + h] := by
  obtain ⟨hi, hj, _⟩ := distinct ne
  constructor <;> funext k <;> fin_cases k <;>
    simp [coords, axes, radial_path, ne, ne.symm, hi, hi.symm, hj]

theorem centre {q : UnitCube} (hq : q.closedTile ⊆ container 3)
    (hz : |q.center (permute s i) - 3 / 2| ≤ 1 / 2) (hl : Large s v i q)
    (hw : location s (.inr (v, i)) ∈ q.closedTile) :
    bounds (frame s v ne q) (coords s v ne q.center) := by
  have hs (k) : |sign (cornerAt s v) k| = 1 := by unfold sign; split <;> norm_num
  have h (k : Direction) (hk : axes s ne k ≠ permute s i)
      (he : (![1 / 2, 1 / 2, 0] : Point3) k = 1 / 2) :
      coords s v ne q.center k ∈ Set.Icc (-(1 / 10 : ℝ)) (margin (frame s v ne q) k) := by
    have ha := le_abs_self (radial (cornerAt s v) q.center (axes s ne k))
    rw [radial, abs_mul, hs, one_mul] at ha
    unfold coords radial frame
    rw [he]
    constructor <;> linarith only [hl _ hk, ha, signed_center_bound hq (axes s ne) hs k]
  refine ⟨(tile_frame q).signed_permutation _ hs,
    h 0 ((permute_injective s).ne (distinct ne).1) rfl,
    h 1 ((permute_injective s).ne ne.symm) rfl, ?_, ?_⟩
  · simpa [coords, radial, axes, abs_mul, hs] using hz
  · have hw' := (membership s v ne q _).mpr hw
    rw [← path_end s v i j, (paths s v ne _).1] at hw'
    norm_num at hw'
    exact hw'

theorem radial_flip (p : Point3) (k : Direction) :
    radial (cornerAt s v) p k =
      if k = permute s i then -radial (cornerAt s (other v i)) p k
      else radial (cornerAt s (other v i)) p k := by
  have bits : ∀ v i j, (other v i).val.testBit j.val =
      if j = i then !(v.val.testBit j.val) else v.val.testBit j.val := by decide +kernel
  rw [view_other]
  simp only [radial, sign, bits]
  split_ifs <;> simp_all

theorem square : bottom ⊆ coords s v ne '' patch (cornerAt s (other v i)) := by
  rintro a ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2⟩
  let w := cornerAt s (other v i)
  let d (k : Direction) := if k = permute s i then 0 else if k = permute s j then a 1 else a 0
  let p : Point3 := fun k => 3 / 2 + sign w k * (1 / 2 + d k)
  have hp (k) : radial w p k = 1 / 2 + d k := by
    unfold radial p sign
    split <;> ring
  refine ⟨p, ⟨?_, permute s i, ?_⟩, ?_⟩
  · intro k
    change radial w p k ∈ _
    rw [hp]
    unfold d
    split_ifs <;> constructor <;> linarith
  · change radial w p _ = _
    simp [hp, d]
  · obtain ⟨hi, hj, _⟩ := distinct ne
    unfold w at hp
    funext k
    fin_cases k <;>
      simp [coords, axes, radial_flip s v (i := i), hp, d,
        (permute_injective s).eq_iff, hi, hj, ne.symm, h2]

theorem misses {q : UnitCube} {A B : Set Point3}
    (ha : A ⊆ coords s v ne '' B) (hd : Disjoint q.closedTile B) :
    Disjoint (tile (frame s v ne q) (coords s v ne q.center)) A := by
  apply Set.disjoint_left.mpr
  intro p hp h
  obtain ⟨x, hx, rfl⟩ := ha h
  exact Set.disjoint_left.mp hd ((membership s v ne q x).mp hp) hx

/-- The real single-cube assertion in the moving-point argument. -/
def Motion : Prop :=
  ∀ R c, bounds R c → Disjoint (tile R c) bottom →
    ∀ h ∈ Set.Icc (0 : ℝ) (1 / 10),
      ![h, 2 / 25 + h / 5, 1 / 2] ∈ tile R c ∨ ![2 / 25 + h / 5, 0, 1 / 2 + h] ∈ tile R c

theorem motion_of_normalized (motion : Motion) : MotionTest := by
  intro s v i q hq hz hl hw hd j ne h hh
  rw [← membership s v ne, ← membership s v ne q (path s v j (third i j) h),
    (paths s v ne h).1, (paths s v ne h).2]
  exact motion _ _ (centre s v ne hq hz hl hw) (misses s v ne (square s v ne) hd) h hh

end SquarePacking.CubePacking.Seventeen.Normalized
