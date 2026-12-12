module

public import SquarePacking.CubePacking.Seventeen.Six

/-! # Twelve distinct edge owners and their physical tests -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open Atom Finset

/-- The point one fifth of a unit from a midpoint towards v. -/
def fifth (s : View) (v : Vertex) (i : Direction) : Point3 := fun j =>
  if j = permute s i then 3 / 2 + sign (cornerAt s v) j / 5 else midpoint s (edge v i) j

/-- The two rectangles extending one tenth of a unit beyond the incident faces. -/
def wings (s : View) (e : Edge) (q : UnitCube) :=
  ∀ f, incident e f → ∀ t r : ℝ, |t| ≤ 1 / 5 → r ∈ Set.Icc (0 : ℝ) (1 / 10) →
    edgeOffset s e f t r ∈ q.closedTile

theorem wings.segments_subset {s : View} {e : Edge} {q : UnitCube} (h : wings s e q)
    {f : Face} (hf : incident e f) : segments s e f ⊆ q.closedTile := by
  rintro p ⟨t, ⟨ht, rfl⟩ | ⟨ht, rfl⟩⟩
  · exact h f hf _ _ (by linarith) ⟨le_rfl, by norm_num⟩
  · exact h f hf _ _ (by linarith) ⟨by norm_num, le_rfl⟩

/-- The two extra point pairs used for the small-coordinate branch of the
mixed assignment. In the other branch the two transverse coordinates are ≥ 0.4. -/
def cornerTest (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop :=
  let a := permute s i
  |q.center a - 3 / 2| ≤ 1 / 2 ∧
  (Large s v i q ∨
    (Disjoint q.closedTile (patch (cornerAt s (other v i))) →
      ∀ j, i ≠ j → ∀ t ∈ ({1 / 50, 2 / 25} : Set ℝ), probe s v j t ∈ q.closedTile))

/-- The tests for a corner assignment. -/
def pointsTo (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop :=
  location s (.inr (v, i)) ∈ q.closedTile ∧ wings s (edge v i) q ∧ cornerTest s v i q ∧
  fifth s v i ∈ q.closedTile ∧ fifth s (other v i) i ∈ q.closedTile

/-- A single face assignment. The two possible perpendicular segments are
given by the two other edges through the ends of e. -/
def takesFace (s : View) (e : Edge) (f : Face) (q : UnitCube) : Prop :=
  onFace q (faceAt s f) ∧ (∀ g, onFace q (faceAt s g) → g = f) ∧
  ∀ v i j, i ≠ j → edge v i = e → side v (third i j) = f →
    ∃ p ∈ q.closedTile, p ∈ segments s (edge v j) f ∨ p ∈ segments s (edge (other v i) j) f

def several (s : View) (q : UnitCube) : Prop :=
  ∃ f g, f ≠ g ∧ onFace q (faceAt s f) ∧ onFace q (faceAt s g)

def fullEnd (s : View) (e : Edge) (q : UnitCube) : Prop :=
  ∃ v i, edge v i = e ∧ tripleAt q (cornerAt s v)

variable {P : Room}

structure Owners (D : Diagram P false) where
  owner : Edge → Tile
  inj : Function.Injective owner
  hits : ∀ e, midpoint D.view e ∈ (P.tile (owner e)).closedTile

namespace Owners

variable {D : Diagram P false} (O : Owners D)

theorem exists_owners [Orientation.Cover] (D : Diagram P false) : Nonempty (Owners D) := by
  obtain ⟨f, hf, hm⟩ := P.twelve_owners D.size
  exact ⟨⟨f ∘ edgeAt D.view, hf.comp (edge_injective D.view), fun e => mem_mids.mp (hm _)⟩⟩

def tile (e : Edge) := P.tile (O.owner e)

theorem active (e : Edge) : O.owner e ∈ P.active :=
  P.mem_active.mpr ⟨_, mem_mids.mpr (O.hits e)⟩

theorem only [Orientation.Cover] (e : Edge) :
    mids (O.tile e) = {edgeAt D.view e} := by
  ext d
  have hm : edgeAt D.view e ∈ mids (O.tile e) := mem_mids.mpr (O.hits e)
  rw [mem_singleton]
  exact ⟨fun hd => P.owner_unique D.size _ hd hm, fun he => he.symm ▸ hm⟩

theorem apart {e g : Edge} (he : e ≠ g) :
    Disjoint (O.tile e).closedTile (O.tile g).closedTile := P.apart (O.inj.ne he)

def aims (v : Vertex) (i : Direction) :=
  pointsTo D.view v i (O.tile (edge v i)) ∧ ¬fullEnd D.view (edge v i) (O.tile (edge v i))

def complete (v : Vertex) (i : Direction) :=
  tripleAt (O.tile (edge v i)) (cornerAt D.view v)

def heavy (e : Edge) := fullEnd D.view e (O.tile e)
def two (e : Edge) := several D.view (O.tile e) ∧ ¬O.heavy e
def assignedTo (e : Edge) (f : Face) := takesFace D.view e f (O.tile e)
def guards (v : Vertex) (i : Direction) :=
  fifth D.view v i ∈ (O.tile (edge v i)).closedTile

def excluded (D : Diagram P false) (v : Vertex) (i : Direction) :=
  ∀ t : ↥P.off, D.tag t = some (cornerAt D.view v) →
    fifth D.view v i ∉ (P.tile t).closedTile

def truth : Atom → Prop
  | .central => D.center = true
  | .shape m => D.mask = m
  | .available v => D.free v
  | .arrow v i => O.aims v i
  | .directed e => ∃ v i, O.aims v i ∧ edge v i = e
  | .triple v i => O.complete v i
  | .hasTriple => ∃ e, O.heavy e
  | .multiple e => O.two e
  | .used f => ∃ e, onFace (O.tile e) (faceAt D.view f)
  | .owns e f => onFace (O.tile e) (faceAt D.view f)
  | .assigned e f => O.assignedTo e f
  | .protects v i => O.guards v i
  | .blocked v i => excluded D v i
  | _ => False

theorem directed_wings {e : Edge} (hd : O.truth (directed e)) : wings D.view e (O.tile e) := by
  obtain ⟨v, i, ha, rfl⟩ := hd
  exact ha.1.2.1

theorem directed_protects {v i} (hd : O.truth (directed (edge v i))) : O.guards v i := by
  obtain ⟨u, j, ha, he⟩ := hd
  obtain ⟨rfl, hv⟩ := (edges_distinct _ _ _ _).mp he
  unfold guards
  rw [← he]
  rcases hv with rfl | rfl
  · exact ha.1.2.2.2.1
  · exact ha.1.2.2.2.2

theorem guard_excludes {v i} (hg : O.guards v i) : excluded D v i := by
  intro t _ ht
  have he : O.owner (edge v i) = t := P.same hg ht
  exact mem_compl.mp (O.active _) (he.symm ▸ t.property)

theorem valid_protection : Valid O.truth protection := by
  apply valid_flat
  rintro ⟨v, i⟩ _
  apply valid_cons
  · exact fun hs => ⟨protects v i, by simp,
      O.directed_protects (v := v) (i := i) (hs (directed (edge v i)) (by simp))⟩
  apply valid_cons
  · exact fun hs => ⟨blocked v i, by simp,
      O.guard_excludes (v := v) (i := i) (hs (protects v i) (by simp))⟩
  simp [Valid]

end Owners
end SquarePacking.CubePacking.Seventeen
