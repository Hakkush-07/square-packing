module

public import SquarePacking.Piercing.Planar.Periodic.Incidence

/-! # Lifting the induced graph to a single test square

A selected orbit has a unique representative in the square. If both
endpoints of a Delaunay edge are selected, the shift is common to both.
Orient the selected edges by lexicographic order to count them once.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {q : UnitCube 2} {x y z : Point 2}

theorem convex_tile (q : UnitCube 2) : Convex ℝ q.closedTile := by
  intro x hx y hy a b ha hb hab
  have eq : a • x + b • y - q.center = a • (x - q.center) + b • (y - q.center) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  unfold UnitCube.closedTile at *
  simp only [Set.mem_preimage, UnitCube.coord, eq, map_add, map_smul] at *
  exact convex_Icc _ _ hx hy ha hb hab

theorem selected_iff_add : selected P q x ↔ ∃ u : P.periods, x + u.val ∈ q.closedTile := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨-u, by simpa [sub_eq_add_neg] using hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨-u, by simpa using hu⟩

theorem selected_add (t : P.periods) : selected P q (x + t.val) ↔ selected P q x := by
  rw [selected_iff_add, selected_iff_add]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨t + u, by simpa [add_assoc] using hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u - t, by simpa [add_assoc] using hu⟩

private theorem selected_close (hw : Wide P) (h : distanceSq x y ≤ 2)
    {u t : P.periods} (hx : x + u.val ∈ q.closedTile) (hy : y + t.val ∈ q.closedTile) :
    u = t := by
  have coord {a : Point 2} (ha : a ∈ q.closedTile) (i : Fin 2) :
      |a i - q.center i| ≤ 1 := by
    apply square_distance (R := q.orientation.symm)
    simpa [square] using ha
  apply hw
  intro i
  have bound : |x i - y i| ≤ 2 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    exact (component_sq_le x y i).trans (h.trans (by norm_num))
  have a := abs_le.mp (coord hx i)
  have b := abs_le.mp (coord hy i)
  simp only [Pi.add_apply] at a b
  rw [abs_le]
  constructor <;> linarith only [a,b,abs_le.mp bound]

open Classical in
def liftSite (P : PeriodicCover 2) (q : UnitCube 2) (x : Point 2) : Point 2 :=
  if h : selected P q x then x + (selected_iff_add.mp h).choose.val else x

theorem liftSite_eq (hw : Wide P) {u : P.periods} (hx : x + u.val ∈ q.closedTile) :
    liftSite P q x = x + u.val := by
  have hit : selected P q x := selected_iff_add.mpr ⟨u,hx⟩
  rw [liftSite, dite_eq_left hit, selected_close hw (x := x) (y := x) (by simp [distanceSq])
    (selected_iff_add.mp hit).choose_spec hx]

theorem liftSite_mem (h : selected P q x) : liftSite P q x ∈ q.closedTile := by
  rw [liftSite, dite_eq_left h]
  exact (selected_iff_add.mp h).choose_spec

theorem DTriangle.lift_edge (hw : Wide P) (f : DTriangle P x y z)
    (hx : selected P q x) (hy : selected P q y) :
    ∃ u : P.periods, liftSite P q x = x + u.val ∧ liftSite P q y = y + u.val := by
  obtain ⟨u, hu⟩ := selected_iff_add.mp hx
  obtain ⟨t, ht⟩ := selected_iff_add.mp hy
  obtain rfl := selected_close hw f.length_bound hu ht
  exact ⟨u, liftSite_eq hw hu, liftSite_eq hw ht⟩

abbrev HitVertex (P : PeriodicCover 2) (q : UnitCube 2) :=
  {a : ↥P.marks // selected P q a.val}

def position (a : HitVertex P q) := liftSite P q a.val.val

theorem hit_vertex_nonempty (P : PeriodicCover 2) (q : UnitCube 2) : Nonempty (HitVertex P q) := by
  obtain ⟨x,hx,u,hu⟩ := P.hit q
  exact ⟨⟨⟨x,hx⟩, selected_iff_add.mpr ⟨u,hu⟩⟩⟩

theorem lift_vertex (hw : Wide P) (hx : x ∈ marked P) (hit : selected P q x) :
    ∃ a : HitVertex P q, position a = liftSite P q x := by
  obtain ⟨p,hp,t,rfl⟩ := hx
  obtain ⟨u,hu⟩ := selected_iff_add.mp hit
  refine ⟨⟨⟨p,hp⟩, (selected_add t).mp hit⟩, ?_⟩
  have h : p + (t + u : P.periods).val ∈ q.closedTile := by simpa [add_assoc] using hu
  change liftSite P q p = _
  rw [liftSite_eq hw h, liftSite_eq hw hu, AddSubgroup.coe_add, add_assoc]

theorem siteKey_add_lt (x y v : Point 2) :
    siteKey (x + v) < siteKey (y + v) ↔ siteKey x < siteKey y := by
  simp [siteKey, Prod.Lex.toLex_lt_toLex]

namespace PeriodFaces

variable (D : PeriodFaces P) (q : UnitCube 2)

def forward (e : Dart P) : Prop :=
  selected P q (D.tail e) ∧ selected P q (D.head e) ∧ siteKey (D.tail e) < siteKey (D.head e)

abbrev HitEdge := {e : Dart P // D.forward q e}

abbrev HitFace := {i : FaceIndex P // ∀ j, selected P q (D.v i j)}

variable {q}

theorem lifted (hw : Wide P) (e : D.HitEdge q) :
    ∃ u : P.periods, liftSite P q (D.tail e.val) = D.tail e.val + u.val ∧
      liftSite P q (D.head e.val) = D.head e.val + u.val :=
  (D.tri e.val).lift_edge hw e.property.1 e.property.2.1

theorem lifted_injective (hw : Wide P) (e f : D.HitEdge q)
    (a : liftSite P q (D.tail e.val) = liftSite P q (D.tail f.val))
    (b : liftSite P q (D.head e.val) = liftSite P q (D.head f.val)) : e = f := by
  obtain ⟨_, eu, ev⟩ := D.lifted hw e
  obtain ⟨_, fu, fv⟩ := D.lifted hw f
  rw [eu, fu] at a
  rw [ev, fv] at b
  exact Subtype.ext (D.same_dart a b).1

theorem lifted_lt (hw : Wide P) (e : D.HitEdge q) :
    siteKey (liftSite P q (D.tail e.val)) < siteKey (liftSite P q (D.head e.val)) := by
  obtain ⟨u, a, b⟩ := D.lifted hw e
  rw [a,b,siteKey_add_lt]
  exact e.property.2.2

open Classical in
theorem count_edges (hw : Wide P) (q : UnitCube 2) :
    (∑ i, ∑ j, if selected P q (D.v i j) ∧ selected P q (D.v i (j + 1)) then 1 else 0) =
      2 * Fintype.card (D.HitEdge q) := by
  let f (e : Dart P) : ℕ := if D.forward q e then 1 else 0
  have card : Fintype.card (D.HitEdge q) = ∑ e, f e := by
    rw [Fintype.card_subtype, Finset.card_filter]
  rw [card]
  conv_rhs =>
    rw [two_mul]
    lhs
    rw [← Equiv.sum_comp (D.opposite hw) f]
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let e := (i,j)
  have ht : selected P q (D.tail (D.back hw e)) ↔ selected P q (D.head e) := by
    rw [← selected_add (D.offset hw e), D.back_tail]
  have hh : selected P q (D.head (D.back hw e)) ↔ selected P q (D.tail e) := by
    rw [← selected_add (D.offset hw e), D.back_head]
  have lt : siteKey (D.tail (D.back hw e)) < siteKey (D.head (D.back hw e)) ↔
      siteKey (D.head e) < siteKey (D.tail e) := by
    rw [← siteKey_add_lt _ _ (D.offset hw e).val, D.back_tail, D.back_head]
  change (if selected P q (D.tail e) ∧ selected P q (D.head e) then 1 else 0) =
    f (D.back hw e) + f e
  simp only [f, forward, ht, hh, lt]
  have ne := siteKey_injective.ne (D.tri e).ne
  split_ifs <;> first | omega | grind

end PeriodFaces
end SquarePacking.Piercing.Planar
