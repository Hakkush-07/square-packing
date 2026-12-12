module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Circle
public import Mathlib.Order.Prod.Lex.Basic

/-! # Periodic empty circles and a consistent choice of diagonals

The marks nearest to a centre form a finite set. Its lexicographically
least point will be the apex of a fan. This choice commutes with every
period translation, even when the polygon crosses the cell boundary.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {x y z c : Point 2}

theorem marked_add (hx : x ∈ marked P) (u : P.periods) : x + u.val ∈ marked P := by
  obtain ⟨a, ha, v, rfl⟩ := hx
  exact ⟨a, ha, v + u, add_assoc _ _ _⟩

theorem turn_add (x y z t : Point 2) : turn (x + t) (y + t) (z + t) = turn x y z := by
  simp [turn]

theorem distanceSq_add (x y t : Point 2) : distanceSq (x + t) (y + t) = distanceSq x y := by
  simp [distanceSq]

theorem OnEmpty.shift (h : OnEmpty P c x) (u : P.periods) :
    OnEmpty P (c + u.val) (x + u.val) := by
  refine ⟨marked_add h.1 u, fun p hp => ?_⟩
  have hi := h.2 _ (marked_add hp (-u))
  rw [← distanceSq_add (p + (-u : P.periods).val) c u.val,
      show p + (-u : P.periods).val + u.val = p from neg_add_cancel_right _ _] at hi
  rw [distanceSq_add]; exact hi

theorem OnEmpty.unshift (h : OnEmpty P (c + x) y) (hx : x ∈ P.periods) :
    OnEmpty P c (y - x) := by
  simpa only [AddSubgroup.coe_neg, sub_eq_add_neg, add_neg_cancel_right] using
    h.shift (-(⟨x, hx⟩ : P.periods))

/-- Every point of the plane is within half a diagonal of a mark. -/
theorem OnEmpty.radius (h : OnEmpty P c x) : distanceSq x c ≤ 1 / 2 := by
  let q : UnitCube 2 := ⟨c, .refl ℝ _⟩
  obtain ⟨p, hp, hit⟩ := marked_hit P q
  have bound (i : Fin 2) : (p i - c i) ^ 2 ≤ 1 / 4 := by
    have hi : |p i - c i| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hit i
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hi 2, sq_abs (p i - c i)]
  exact (h.2 p hp).trans (by unfold distanceSq; linarith only [bound 0, bound 1])

theorem OnEmpty.chord (hx : OnEmpty P c x) (hy : OnEmpty P c y) :
    distanceSq x y ≤ 2 := by
  have h := hx.radius
  have k := hy.radius
  unfold distanceSq at h k ⊢
  linarith only [h, k, sq_nonneg (x 0 + y 0 - 2 * c 0), sq_nonneg (x 1 + y 1 - 2 * c 1)]

theorem finite_sites (hw : Wide P) (x : Point 2) :
    {y ∈ marked P | distanceSq x y ≤ 4}.Finite := by
  let F : Frame := .refl ℝ _
  refine ((finite_near hw F x).image (fun u => u + x)).subset ?_
  rintro y ⟨hy, hd⟩
  refine ⟨y - x, ⟨⟨y, hy, rfl⟩, ?_⟩, sub_add_cancel _ _⟩
  simp only [Pi.sub_apply]
  unfold distanceSq at hd
  linarith only [hd]

theorem finite_onEmpty (hw : Wide P) (c : Point 2) : {x | OnEmpty P c x}.Finite := by
  apply (finite_sites hw c).subset
  intro x (hx : OnEmpty P c x)
  have h := hx.radius
  refine ⟨hx.1, ?_⟩
  unfold distanceSq at h ⊢
  linarith only [h]

def siteKey (x : Point 2) := toLex (x 0, x 1)

theorem siteKey_injective : Function.Injective siteKey := by
  intro x y h
  exact funext (Fin.forall_fin_two.mpr (Prod.mk.inj (toLex.injective h)))

/-- Choose one apex in each polygon, in the original coordinates. -/
def Apex (P : PeriodicCover 2) (c x : Point 2) : Prop :=
  OnEmpty P c x ∧ ∀ y, OnEmpty P c y → siteKey x ≤ siteKey y

theorem Apex.unique (hx : Apex P c x) (hy : Apex P c y) : x = y :=
  siteKey_injective (le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1))

theorem Apex.shift (h : Apex P c x) (u : P.periods) :
    Apex P (c + u.val) (x + u.val) := by
  refine ⟨h.1.shift u, fun y hy => ?_⟩
  have hk := h.2 _ (hy.unshift u.property)
  simp only [siteKey, Prod.Lex.toLex_le_toLex, Pi.add_apply, Pi.sub_apply] at hk ⊢
  rcases hk with a | ⟨a, b⟩
  · exact Or.inl (lt_sub_iff_add_lt.mp a)
  · exact Or.inr ⟨eq_sub_iff_add_eq.mp a, le_sub_iff_add_le.mp b⟩

theorem exists_apex (hw : Wide P) (hx : OnEmpty P c x) : ∃ a, Apex P c a := by
  classical
  let s := (finite_onEmpty hw c).toFinset
  have mem (p) : p ∈ s ↔ OnEmpty P c p := Set.Finite.mem_toFinset _
  obtain ⟨a, ha, best⟩ := s.exists_min_image siteKey ⟨x, (mem _).mpr hx⟩
  exact ⟨a, (mem _).mp ha, fun y hy => best y ((mem y).mpr hy)⟩

end SquarePacking.Piercing.Planar
