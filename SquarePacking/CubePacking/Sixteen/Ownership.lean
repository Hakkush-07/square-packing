module

public import SquarePacking.CubePacking.Sixteen.Available
public import SquarePacking.CubePacking.Sixteen.Double
public import SquarePacking.CubePacking.Sixteen.Arcs
public import SquarePacking.CubePacking.Seventeen.Paths

/-! # Reconstructing the midpoint and face maps from saturated charges -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset
set_option linter.concreteInstances false

variable {q : Tiles}

theorem Position.all_midpoints (P : Position q) (five : (misses q).card = 5)
    (one : repeats q = 1) (s : View) (e : Fin 12) :
    ∃ i, midpoint s (edgeLabel e) ∈ (q i).closedTile := by
  have hm (i) : 1 + repeated q i = (mids (q i)).card + (if i ∈ misses q then 1 else 0) := by
    simp only [misses, mem_filter, mem_univ, true_and, ← card_eq_zero, repeated]
    split <;> omega
  have sum := sum_congr (s₁ := univ) rfl (fun i _ => hm i)
  unfold repeats at one
  simp [sum_add_distrib, one, five] at sum
  have hall : univ.biUnion (fun i => mids (q i)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_hit_union P.apart _ edgePoint (fun _ _ => mem_mids.mp)]
    simp [Edge]
    omega
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (show edgeAt s (edgeLabel e) ∈
    univ.biUnion (fun i => mids (q i)) by rw [hall]; exact mem_univ _)
  exact ⟨i, mem_mids.mp hi⟩

theorem Position.all_faces (P : Position q) (six : used q = 6) (s : View) (f : Face) :
    ∃ i, location s (.inl f) ∈ (q i).closedTile := by
  classical
  have hall : univ.biUnion (fun i => faceHits (q i)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_hit_union P.apart (fun i => faceHits (q i)) facePoint
      (fun _ _ h => (mem_filter.mp h).2)]
    exact six.ge
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (show faceAt s f ∈
    univ.biUnion (fun i => faceHits (q i)) by rw [hall]; exact mem_univ _)
  exact ⟨i, (mem_filter.mp hi).2⟩

private theorem large_pair {α : Type} {a b : α} {S : Finset α}
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) : 2 ≤ S.card := by
  classical
  have sub : ({a,b} : Finset α) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  simpa [ne] using card_le_card sub

/-- Once a double owner has been put at 7 and 10, equality in the
midpoint budget leaves no additional coincidences of labels. -/
theorem Position.owners (P : Position q) (five : (misses q).card = 5)
    (one : repeats q = 1) (six : used q = 6) (b : onRepeat q ≤ 1)
    (s : View) (a : Fin 16)
    (h₇ : midpoint s (edgeLabel 7) ∈ (q a).closedTile)
    (h₁₀ : midpoint s (edgeLabel 10) ∈ (q a).closedTile) : Nonempty (Sixteen.Owners q) := by
  classical
  choose mid hm using P.all_midpoints five one s
  choose face hf using P.all_faces six s
  have eq₇ := P.unique (hm 7) h₇
  have eq₁₀ := P.unique (hm 10) h₁₀
  let mark (e : Fin 12) := edgeAt s (edgeLabel e)
  have inj : Function.Injective mark := (edge_injective s).comp
    (show Function.Injective edgeLabel by unfold Function.Injective; decide +kernel)
  have pair := large_pair (mem_mids.mpr h₇) (mem_mids.mpr h₁₀)
    (inj.ne (by decide : (7 : Fin 12) ≠ 10))
  have bound : repeated q a ≤ 1 :=
    (single_le_sum (f := repeated q) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans one.le
  have ha : repeated q a = 1 := by unfold repeated at *; omega
  refine ⟨⟨s, P.clearance, P.apart, P.generic, mid, face, hm, hf, ?_, ?_⟩⟩
  · intro e g
    constructor
    · intro eq
      by_cases h : e = g
      · exact .inl h
      have hhit (x) : mark x ∈ mids (q (mid x)) := mem_mids.mpr (hm x)
      have st : mark g ∈ mids (q (mid e)) := eq.symm ▸ hhit g
      have size := large_pair (hhit e) st (inj.ne h)
      have ea : mid e = a := by
        by_contra ne
        have sum := sum_le_sum_of_subset (f := repeated q)
          (subset_univ ({mid e, a} : Finset (Fin 16)))
        rw [sum_insert (by simp [ne]), sum_singleton, ha, ← repeats, one] at sum
        unfold repeated at sum
        omega
      have sub : ({mark 7, mark 10} : Finset Edge) ⊆ mids (q a) :=
        insert_subset (mem_mids.mpr h₇) (singleton_subset_iff.mpr (mem_mids.mpr h₁₀))
      have whole := eq_of_subset_of_card_le sub (by
        simp [inj.eq_iff]
        unfold repeated at bound
        omega)
      have choices (x) (hx : mark x ∈ mids (q (mid e))) : x = 7 ∨ x = 10 := by
        simpa [ea, ← whole, inj.eq_iff] using hx
      have := choices e (hhit e)
      have := choices g st
      omega
    · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [eq₇, eq₁₀]
  · intro i j hi hj
    have ba := (single_le_sum (f := fun t => if repeated q t = 0 then 0 else (faceHits (q t)).card)
      (fun _ _ => Nat.zero_le _) (mem_univ a)).trans b
    simp [ha] at ba
    have hface (f) (h : face f = mid 7) : faceAt s f ∈ faceHits (q a) := by
      apply mem_filter.mpr
      exact ⟨mem_univ _, (h.trans eq₇) ▸ hf f⟩
    by_contra ne
    exact (by omega : ¬2 ≤ (faceHits (q a)).card)
      (large_pair (hface i hi) (hface j hj) ((face_injective s).ne ne))

/-- A saturated allocation, including equality separately in each tile.
In particular the single arrows and groups have no face centres. -/
structure Balanced (q : Tiles) where
  role : Fin 16 → Role
  allocation : Allocation q role
  counts : FaceCounts q role
  exactCost : ∀ i, (role i).required (q i) = (faceHits (q i)).card
  spare : 2 * ∑ i, (role i).grouped + ∑ i, (role i).pair ≤ 14 - 2 * (misses q).card
  total : (∑ f, (counts.c f).total) = 26 + (misses q).card + onRepeat q - 2 * repeats q

/-- The three families of the six-miss checker, using the *same*
direction map and the same set of unoccupied corners throughout. -/
structure SixChecks : Prop where
  central : ∀ {q}, Position q → ∀ (S : SixMiss q) (D : S.Directions), D.NoFull →
    S.free.card = 3 → (faceFree q).card = 7 → used q = 6 →
    (∀ i ∈ busy q, (faceHits (q i)).card = 1) → False
  adjacent : ∀ {q}, Position q → ∀ (S : SixMiss q) (D : S.Directions), D.NoFull →
    S.free.card = 2 → ((faceFree q).card = 4 ∨ (faceFree q).card = 5) →
    ((faceFree q).card = 4 → used q = 6 ∧ ∀ i ∈ busy q, (faceHits (q i)).card = 1) →
    (∃ v ∈ S.free, ∃ i, other v i ∈ S.free) → False
  diagonal : ∀ {q}, Position q → ∀ (S : SixMiss q) (D : S.Directions), D.NoFull →
    S.free.card = 2 → (faceFree q).card = 4 → used q = 6 →
    (∀ i ∈ busy q, (faceHits (q i)).card = 1) →
    (∀ v ∈ S.free, ∀ i, other v i ∉ S.free) → False

theorem SixChecks.exclude (c : SixChecks) (P : Position q) (S : SixMiss q)
    (D : S.Directions) (closed : D.NoFull) : False := by
  have size := S.size
  have bound := S.freeCount
  have single := S.singleFaces
  split at size
  · rename_i h
    rw [ite_eq_left h] at bound single
    have upper := SixMiss.Directions.three closed size
    have count : (faceFree q).card = 7 := by omega
    obtain ⟨allFaces, unique⟩ := single count
    exact c.central P S D closed size count allFaces unique
  · rename_i h
    rw [ite_eq_right h] at bound single
    obtain ⟨upper, isolated⟩ := SixMiss.Directions.two closed size
    by_cases adj : ∃ v ∈ S.free, ∃ i, other v i ∈ S.free
    · exact c.adjacent P S D closed size (by omega) single adj
    have sep : ∀ v ∈ S.free, ∀ i, other v i ∉ S.free := fun v hv i hi => adj ⟨v,hv,i,hi⟩
    have count : (faceFree q).card = 4 := by have := isolated sep; omega
    obtain ⟨allFaces, unique⟩ := single count
    exact c.diagonal P S D closed size count allFaces unique sep

/-- At four misses all twelve midpoint labels occur exactly once.
Separate the paired tests from the single-face relay argument. -/
structure FourChecks : Prop where
  paired : ∀ {q}, Position q → (misses q).card = 4 → ∀ B : Balanced q,
    repeats q = 0 → used q = 6 → (∀ f, (B.counts.c f).total = 5) →
    0 < ∑ i, (B.role i).pair → False
  singles : ∀ {q}, Position q → (misses q).card = 4 → ∀ B : Balanced q,
    repeats q = 0 → used q = 6 → (∀ f, (B.counts.c f).total = 5) →
    (∑ i, (B.role i).pair) = 0 → Nonempty (Transfers q)

/-- Only the opposite type involves the other faces. For the skew and
antipodal types the fourteen single-tile tests use at most one centre. -/
structure OwnershipChecks : Prop where
  six : SixChecks
  faces : ∀ {q r}, Position q → (misses q).card ∈ Set.Icc 4 5 → Allocation q r →
    Nonempty (FaceCounts q r)
  four : FourChecks
  opposite : ∀ {q}, Position q → (misses q).card = 5 → ∀ B : Balanced q,
    ∀ s a, DoubleAt s 4 (q a) → Seventeen.onFace (q a) (faceAt s 1) →
    (B.counts.c (faceAt s 1)).total ≤ 4
  separate : ∀ (t : UnitCube), t.closedTile ⊆ container 3 →
    ∀ s, ¬DoubleAt s 0 t ∧ ¬DoubleAt s 2 t

theorem OwnershipChecks.balance [Orientation.Cover] [FaceTest.Cover]
    [Patch.Oblique.Certificate] [Patch.Triangle.Cover] (checks : OwnershipChecks)
    (P : Position q) (m : (misses q).card ∈ Set.Icc 4 5) (assign : AssignmentChecks) :
    Nonempty (Balanced q) := by
  obtain ⟨r, hr⟩ := P.allocate assign.roles m.2
  obtain ⟨h⟩ := checks.faces P m hr
  obtain ⟨cost, total⟩ := h.equality hr m P.budgets P
  exact ⟨⟨r,hr,h,cost,hr.spare P.budgets,total⟩⟩

theorem OwnershipChecks.classify [Orientation.Cover] [Transverse.Cover] [FaceTest.Cover]
    [Patch.Oblique.Certificate] [Patch.Triangle.Cover]
    (checks : OwnershipChecks) (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R))
    (assign : AssignmentChecks) {q : Tiles} (h : Position q) :
    (misses q).card = 5 ∧ Nonempty (Balanced q) ∧ Nonempty (Sixteen.Owners q) := by
  have b := h.budgets
  have motion := Normalized.motion_of_normalized (paths_motion flat tilted)
  have six : (misses q).card ≠ 6 := by
    intro m
    obtain ⟨S⟩ := h.six m
    obtain ⟨arrows⟩ := S.directions h
    exact checks.six.exclude h S arrows (arrows.no_full h motion)
  have seven : (misses q).card ≠ 7 := fun e =>
    h.no_seven e motion
  have := b.range
  obtain ⟨B⟩ := checks.balance h ⟨by omega, by omega⟩ assign
  let C := B.counts.census B.allocation
  by_cases four : (misses q).card = 4
  · obtain ⟨zero, allFaces, full⟩ := C.four h four b
    rcases Nat.eq_zero_or_pos (∑ i, (B.role i).pair) with hp | hp
    · obtain ⟨T⟩ := checks.four.singles h four B zero allFaces full hp
      exact (T.impossible h).elim
    exact (checks.four.paired h four B zero allFaces full hp).elim
  have five : (misses q).card = 5 := by omega
  refine ⟨five, ⟨B⟩, ?_⟩
  obtain ⟨one, atMost, full⟩ := C.saturated h five b
  obtain ⟨s, i, a, kind, hit⟩ := Position.double_view one atMost
  rcases kind with rfl | rfl | rfl | rfl
  · apply h.owners five one full atMost s a
    · apply mem_mids.mp; rw [hit.1]; simp
    · apply mem_mids.mp; rw [hit.1]; simp
  · have centre := hit.opposite_centre
    have two : 2 ≤ (mids (q a)).card := by
      rw [hit.1]
      simp [(edge_injective s).ne (by decide : edgeLabel 7 ≠ edgeLabel 4)]
    have filled := C.full h five b (repeat_positive two centre) (faceAt s 1)
    have bound := checks.opposite h five B s a hit centre
    change (B.counts.c (faceAt s 1)).total = 5 at filled
    omega
  · exact ((checks.separate _ (h.contained a) s).1 hit).elim
  · exact ((checks.separate _ (h.contained a) s).2 hit).elim

theorem OwnershipChecks.reduction [Orientation.Cover] [Transverse.Cover] [FaceTest.Cover]
    [Patch.Oblique.Certificate] [Patch.Triangle.Cover]
    (checks : OwnershipChecks) (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R))
    (assign : AssignmentChecks) : OwnerReduction := by
  intro x p _ hx apart
  obtain ⟨t, h⟩ := exists_position p hx apart
  exact ⟨t, (checks.classify flat tilted assign h).2.2⟩

end SquarePacking.CubePacking.Sixteen
