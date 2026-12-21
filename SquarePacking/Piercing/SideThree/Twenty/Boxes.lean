module

public import SquarePacking.Piercing.SideThree.Twenty.Chords
public import SquarePacking.Piercing.SideThree.Twenty.Data

/-! # From the centre subdivision and signed violations to physical hits -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.SideThree.Twenty

open CubePacking.TwentyTwo CubePacking.Nineteen CubePacking.Seventeen

open HypercubePacking
abbrev Vec := Fin 3 → ℝ

def inRegion (r : Region) (u : Vec) : Prop :=
  ∀ j, ((r.bounds j).1 : ℝ) ≤ 1000 * u j ∧ 1000 * u j ≤ (r.bounds j).2

def Domain (u d : Vec) : Prop :=
  0 ≤ u 1 ∧ 0 ≤ u 2 ∧ ∀ i, 13 / 100 ≤ d i ∧ d i ≤ 1 / 2 ∧ |u i| ≤ 1 / 2 + d i

/-- A mark in the chosen order of the ambient coordinates. -/
def Listed (u : Vec) (π : Equiv.Perm (Fin 3)) (x y z : ℝ) : Prop :=
  ∃ m : Fin 20, ∀ i, ![x, y, z] i = u (π i) - (offset m (π i) : ℝ) / 1000

def Single (d : Vec) (x y z : ℝ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 4 ∨
  (|x| ≤ d 0 ∧ |y| ≤ d 1 ∧ |z| ≤ d 2) ∨
  (|x| ≤ d 0 ∧ |y| ≤ 61 / 200 ∧ |z| ≤ d 2) ∨
  (|x| ≤ d 0 ∧ y ^ 2 + z ^ 2 ≤ (393 / 1000 : ℝ) ^ 2) ∨
  (|x| ≤ max (1 / 10) (d 0 - 1 / 10) ∧ y ^ 2 + z ^ 2 ≤ (437 / 1000 : ℝ) ^ 2) ∨
  (|x| ≤ max (86 / 1000) (d 0 - 86 / 1000) ∧ y ^ 2 + z ^ 2 ≤ (431 / 1000 : ℝ) ^ 2)

theorem Single.inside {R : Mat} (hr : IsFrame R) {x y z} (h : Single (margin R) x y z) :
    Inside R x y z := by
  rcases h with h | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, h⟩ | ⟨hx, h⟩ | ⟨hx, h⟩
  · exact inside_ball hr (by linarith)
  · exact inside_inner hr hx hy hz
  · exact inside_rectangle_305 hr hx hy hz
  · exact inside_disk_393 hr hx h
  · exact inside_disk_437 hr hx h
  · exact inside_disk_431 hr hx h

def Direct (u d : Vec) (π : Equiv.Perm (Fin 3)) : Prop :=
  (∃ x y z, Listed u π x y z ∧ Single d x y z) ∨
  (∃ x y t, Listed u π x y t ∧ Listed u π x y (t - 1) ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (x ^ 2 + y ^ 2 ≤ (2071 / 10000 : ℝ) ^ 2 ∨
      (|x| ≤ d 0 - 86 / 1000 ∧ |y| ≤ d 1 - 86 / 1000))) ∨
  (∃ x y z t, Listed u π x y t ∧ Listed u π x y (t - 1) ∧
    Listed u π x z t ∧ Listed u π x z (t - 1) ∧ 0 ≤ t ∧ t ≤ 1 ∧
    |x| ≤ max (1 / 5) (d 0 - 1 / 10) ∧ y ≤ 0 ∧ 0 ≤ z ∧ z - y ≤ 414 / 1000 ∧
    Single d x y 0 ∧ Single d x z 0)

def CenterChecks : Prop := ∀ u d, Domain u d →
  (∃ r, inRegion r u) ∨ ∃ π : Equiv.Perm (Fin 3), Direct u (d ∘ π) π

def Miss (R : Mat) (u : Vec) : Prop :=
  ∀ m : Fin 20, ∃ j, 1 / 2 < |∑ i, R i j * (u i - (offset m i : ℝ) / 1000)|

/-- Signed face assignments excluded by each orientation tree. -/
def RotationChecks (r : Region) : Prop :=
  ∀ R u, IsFrame R → Domain u (margin R) → inRegion r u → ¬Miss R u

theorem Direct.hit (widths : WidthChecks) {u : Vec} {π : Equiv.Perm (Fin 3)}
    {R : Mat} (hr : IsFrame R) (h : Direct u (margin R ∘ π) π) : ¬Miss R u := by
  let S := R.submatrix π (Equiv.refl _)
  have hf : IsFrame S := hr.reindex _ _
  have hd : margin R ∘ π = margin S := by
    ext i
    simp only [Function.comp_apply, margin, S, width_reindex]
  rw [hd] at h
  intro miss
  have bad {x y z} (l : Listed u π x y z) (h : Inside S x y z) : False := by
    obtain ⟨m, hm⟩ := l
    obtain ⟨j, hj⟩ := miss m
    rw [← Equiv.sum_comp π (fun i => R i j * (u i - (offset m i : ℝ) / 1000)),
      Fin.sum_univ_three, ← hm 0, ← hm 1, ← hm 2] at hj
    exact hj.not_ge (h j)
  rcases h with ⟨_, _, _, l, g⟩ | ⟨_, _, _, l, l', ht, ht', g⟩ |
    ⟨_, _, _, _, l, l', k, k', ht, ht', ha, hu, hv, hw, c, c'⟩
  · exact bad l (g.inside hf)
  · exact (inset_chord hf ht ht' g).elim (bad l) (bad l')
  · exact (strip_chords widths hf ha hu hv hw (c.inside hf) (c'.inside hf) ht ht').elim
      (fun h => h.elim (bad l) (bad l')) (fun h => h.elim (bad k) (bad k'))

private def foldSign (u : Vec) (i : Fin 3) : ℝ := if i = 0 ∨ 0 ≤ u i then 1 else -1

private theorem foldMarks (u : Vec) (m : Fin 20) :
    ∃ n, ∀ i, (offset n i : ℝ) = foldSign u i * offset m i := by
  have symm : ∀ a b : Bool, ∀ m, ∃ n, ∀ i,
      offset n i = ![1, if a then 1 else -1, if b then 1 else -1] i * offset m i := by
    decide +kernel
  obtain ⟨n, hn⟩ := symm (decide (0 ≤ u 1)) (decide (0 ≤ u 2)) m
  refine ⟨n, fun i => ?_⟩
  rw [hn]
  fin_cases i <;> simp [foldSign]

private theorem fold_tile {q : UnitCube 3} (fits : q.closedTile ⊆ container 3 3)
    (miss : ∀ m, mark m ∉ q.closedTile) : ∃ R u, IsFrame R ∧ Domain u (margin R) ∧
      (∀ r, inRegion r u ↔ r.contains q.center) ∧ Miss R u := by
  let a : Vec := fun i => q.center i - 3 / 2
  let s := foldSign a
  let u : Vec := ![a 0, |a 1|, |a 2|]
  have hs (i) : |s i| = 1 := by unfold s foldSign; split <;> norm_num
  have he (i) : s i * u i = a i := by
    have aux (x : ℝ) : (if 0 ≤ x then (1:ℝ) else -1) * |x| = x := by
      split <;> rename_i h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    fin_cases i <;> simp [s, u, foldSign, aux]
  let R := signedRows q.heightRow (Equiv.refl _) s
  have hr : IsFrame R := (tile_frame q).signed_permutation _ hs
  refine ⟨R, u, hr, ⟨abs_nonneg _, abs_nonneg _, fun i =>
    ⟨(hr.margin_bounds i).1, (hr.margin_bounds i).2, ?_⟩⟩, fun r => Iff.rfl, ?_⟩
  · have hb : |a i| ≤ 1 / 2 + margin R i := signed_center_bound fits (Equiv.refl _) hs i
    rwa [← he i, abs_mul, hs, one_mul] at hb
  intro m
  by_contra! none
  obtain ⟨n, hn⟩ := foldMarks a m
  apply miss n
  let v : Vec := fun i => u i - (offset m i : ℝ) / 1000
  apply mem_of_signed_inside (Equiv.refl _) s v
  · intro i
    change 3 / 2 + (offset n i : ℝ) / 1000 - q.center i = -s i * v i
    have hi : s i * u i = q.center i - 3 / 2 := he i
    rw [hn]
    change 3 / 2 + s i * offset m i / 1000 - q.center i = -s i * (u i - (offset m i : ℝ) / 1000)
    linarith
  · intro j
    have hj := none j
    rw [Fin.sum_univ_three] at hj
    exact hj

theorem CenterChecks.reduction (h : CenterChecks) (w : WidthChecks) : CenterReduction := by
  intro q hq miss
  obtain ⟨_, _, hr, hd, regions, hm⟩ := fold_tile hq miss
  rcases h _ _ hd with ⟨r, h⟩ | ⟨π, h⟩
  · exact ⟨r,(regions r).mp h⟩
  · exact (h.hit w hr hm).elim

theorem RotationChecks.covered {r} (checks : RotationChecks r) : RegionCovered r := by
  intro q hq region
  by_contra! miss
  obtain ⟨R, u, hr, hd, regions, hm⟩ := fold_tile hq miss
  exact checks R u hr hd ((regions r).mpr region) hm

end SquarePacking.Piercing.SideThree.Twenty
