module

public import SquarePacking.CubePacking.SideThree.Representatives

/-! # Two motions at a split corner

For each cyclic ordering of the three directions we follow three paths. At
each time every tile must meet one of two paths. Disjointness makes this
choice unique, and connectedness prevents the choice from changing.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

/-- A point obtained from a corner by increasing one signed coordinate. -/
def probe (s : View) (v : Vertex) (i : Direction) (r : ℝ) : Point3 := fun k =>
  3 / 2 + sign (cornerAt s v) k * (1 / 2 + if k = permute s i then r else 0)

/-- From the probe in direction j to the shifted mark in direction i. -/
def path (s : View) (v : Vertex) (i j : Direction) (h : ℝ) : Point3 := fun k =>
  3 / 2 + sign (cornerAt s v) k * (1 / 2 +
    if k = permute s i then 0 else if k = permute s j then 2 / 25 + h / 5 else h)

theorem path_start (s : View) (v : Vertex) {i j : Direction} (ne : i ≠ j) :
    path s v i j 0 = probe s v j (2 / 25) := by
  funext k
  by_cases hi : k = permute s i
  · subst k
    simp [path, probe, (permute_injective s).ne ne]
  · simp [path, probe, hi]

theorem path_end (s : View) (v : Vertex) (i j : Direction) :
    path s v i j (1 / 10) = location s (.inr (v, i)) := by
  funext k
  simp only [path, location, shifted]
  split_ifs <;> ring

theorem continuous_path (s : View) (v : Vertex) (i j : Direction) :
    Continuous (path s v i j) := by
  apply continuous_pi
  intro k
  unfold path
  split_ifs <;> fun_prop

def Moves (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop :=
  ∀ j, i ≠ j → ∀ h ∈ Set.Icc (0 : ℝ) (1 / 10),
    path s v i j h ∈ q.closedTile ∨ path s v j (third i j) h ∈ q.closedTile

def Both (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop :=
  ∀ j, i ≠ j → probe s v j (2 / 25) ∈ q.closedTile

def Large (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop :=
  ∀ j, j ≠ permute s i → 2 / 5 ≤ sign (cornerAt s v) j * (q.center j - 3 / 2)

/-- The single-tile moving-point condition in a local frame at the corner. -/
def MotionTest : Prop :=
  ∀ (s : View) (v : Vertex) (i : Direction) (q : UnitCube),
    q.closedTile ⊆ container 3 → |q.center (permute s i) - 3 / 2| ≤ 1 / 2 →
    Large s v i q → location s (.inr (v, i)) ∈ q.closedTile →
    Disjoint q.closedTile (patch (cornerAt s (other v i))) → Moves s v i q

private theorem cyclic : ∀ i j, i ≠ j →
    j ≠ third i j ∧ third i j ≠ i ∧ third j (third i j) = i ∧ third (third i j) i = j :=
  by decide +kernel

variable {s : View} {v : Vertex} {q : Direction → UnitCube}

/-- If each tile meets one of two neighbouring probes, none can contain both. -/
private theorem not_both (hd : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile)
    (a : ∀ i, Both s v i (q i) ∨ Moves s v i (q i)) (i : Direction) : ¬ Both s v i (q i) := by
  have hit (i j : Direction) (ne : i ≠ j) :
      probe s v j (2 / 25) ∈ (q i).closedTile ∨
      probe s v (third i j) (2 / 25) ∈ (q i).closedTile := by
    rcases a i with both | moves
    · exact .inl (both j ne)
    · simpa only [path_start s v ne, path_start s v (cyclic i j ne).1] using
        moves j ne 0 ⟨le_rfl, by norm_num⟩
  intro b
  obtain ⟨j, ne⟩ := exists_ne i
  obtain ⟨nj, ni, eq, eq'⟩ := cyclic i j ne.symm
  have h := hit j (third i j) nj
  have g := hit (third i j) i ni
  rw [eq] at h
  rw [eq'] at g
  exact Set.disjoint_left.mp (hd nj)
    (h.resolve_left (Set.disjoint_left.mp (hd ne.symm) (b _ ni.symm)))
    (g.resolve_right (Set.disjoint_left.mp (hd ni.symm) (b j ne.symm)))

/-- At the end the first path is in tile i. It stays there back to time zero. -/
theorem owns_path (hd : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile)
    (endpoints : ∀ i, location s (.inr (v, i)) ∈ (q i).closedTile)
    (moves : ∀ i, Moves s v i (q i)) {i j : Direction} (ne : i ≠ j)
    {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    path s v i j h ∈ (q i).closedTile := by
  let S := path s v i j ⁻¹' (q i).closedTile
  let T := path s v j (third i j) ⁻¹' (q i).closedTile
  have hs : IsClosed S := (q i).isClosed_closedTile.preimage (continuous_path ..)
  have ht : IsClosed T := (q i).isClosed_closedTile.preimage (continuous_path ..)
  have he : (1 / 10 : ℝ) ∈ S := by
    change path s v i j (1 / 10) ∈ (q i).closedTile
    rw [path_end]
    exact endpoints i
  have cover : Set.Icc (0 : ℝ) (1 / 10) ⊆ S ∪ T := fun t ht => moves i j ne t ht
  by_contra hn
  obtain ⟨t, h₀, h₁, h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc S T hs ht cover
    ⟨_, ⟨by norm_num, le_rfl⟩, he⟩ ⟨h, hh, (cover hh).resolve_left hn⟩
  obtain ⟨nj, ni, eq, eq'⟩ := cyclic i j ne
  have a := moves j _ nj t h₀
  have b := moves _ i ni t h₀
  rw [eq] at a
  rw [eq'] at b
  exact Set.disjoint_left.mp (hd nj)
    (a.resolve_left (Set.disjoint_left.mp (hd ne) h₂))
    (b.resolve_right (Set.disjoint_left.mp (hd ni.symm) h₁))

/-- The reverse cyclic ordering forces the other probe into the same tile. -/
theorem two_motions (hd : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile)
    (endpoints : ∀ i, location s (.inr (v, i)) ∈ (q i).closedTile)
    (a : ∀ i, Both s v i (q i) ∨ Moves s v i (q i)) : False := by
  have moves (i : Direction) := (a i).resolve_left (not_both hd a i)
  apply not_both hd a 0
  intro j ne
  rw [← path_start s v ne]
  exact owns_path hd endpoints moves ne ⟨le_rfl, by norm_num⟩

theorem radial_probe (s : View) (v : Vertex) (i k : Direction) (r : ℝ) :
    radial (cornerAt s v) (probe s v i r) k =
      if k = permute s i then 1 / 2 + r else 1 / 2 := by
  simp only [radial, probe, sign]
  split_ifs <;> ring

theorem radial_opposite_probe (s : View) (v : Vertex) (i j k : Direction)
    (hne : i ≠ j) (r : ℝ) :
    radial (cornerAt s (other v i)) (probe s v j r) k =
      if k = permute s i then -(1 / 2) else if k = permute s j then 1 / 2 + r else 1 / 2 := by
  have bits : ∀ v i j, (other v i).val.testBit j.val =
      if j = i then !(v.val.testBit j.val) else v.val.testBit j.val := by decide +kernel
  rw [view_other]
  simp only [radial, probe, sign, bits]
  by_cases hi : k = permute s i
  · subst k
    cases h : (cornerAt s v).val.testBit (permute s i).val <;>
      norm_num [(permute_injective s).ne hne]
  simp only [hi, ↓reduceIte]
  split_ifs <;> ring

end SquarePacking.CubePacking.Seventeen
