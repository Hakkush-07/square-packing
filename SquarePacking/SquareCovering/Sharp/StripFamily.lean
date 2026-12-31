module

public import SquarePacking.SquareCovering.Sharp.ContactOverlap
public import SquarePacking.WastedSpace.SharpWaste.Charging.JointCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint intersections across both axes, with exterior cells included -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {k m : Contact ι}
    {η x w δ : ℝ} {p : Point}
variable {y v : ℝ}

private theorem larger_normal {a b : UnitSquare} (h : InteriorGap a b η p) :
    |b.center.1 - a.center.1| < b.center.2 - a.center.2 := by
  apply abs_lt.mpr
  constructor <;> linarith only [h.pos, abs_le.mp h.xa, abs_le.mp h.xb,
    abs_le.mp h.ya, abs_le.mp h.yb]

private theorem same_pair (h : k.contains tile η p) (g : m.contains tile η p)
    (ids : (k.lower = m.lower ∧ k.upper = m.upper) ∨
      (k.lower = m.upper ∧ k.upper = m.lower)) : k = m := by
  have a := larger_normal h
  have b := larger_normal g
  clear h g
  rcases k with ⟨d,i,j⟩
  rcases m with ⟨e,r,s⟩
  change (i = r ∧ j = s) ∨ (i = s ∧ j = r) at ids
  rcases ids with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases d <;> cases e <;> try rfl
  all_goals
    simp only [TransportDirection.sectionTile, UnitSquare.canonical, UnitSquare.swapAxes,
      Prod.swap] at a b
    linarith only [abs_lt.mp a, abs_lt.mp b]

theorem strip_unique (q : Isolated tile η k)
    (D : k.Valid tile η x w) (E : m.Valid tile η y v)
    (hp : p ∈ intersectionStrip k tile x w) (hp' : p ∈ intersectionStrip m tile y v) :
    k = m := by
  obtain ⟨near, a, b⟩ := strip_pair E hp'
  have left := (q.exact_pair D hp m.lower).mp ((tile _).openTile_subset_closedTile a)
  have right := (q.exact_pair D hp m.upper).mp ((tile _).openTile_subset_closedTile b)
  apply same_pair (strip_pair D hp).1 near
  rcases left with l | l <;> rcases right with r | r
  · exact (E.distinct (l.trans r.symm)).elim
  · exact Or.inl ⟨l.symm, r.symm⟩
  · exact Or.inr ⟨r.symm, l.symm⟩
  exact (E.distinct (l.trans r.symm)).elim

/-- The sign of the face difference is reversed in the cover. -/
def overlapArea (F : Family tile η) := -F.total

def strips (F : Family tile η) :=
  ⋃ k ∈ F.keys, intersectionStrip k tile (F.mid k) (F.width k)

def PrivateStrips (F : Family tile η) := ∀ k ∈ F.keys, Isolated tile η k

variable {F G : Family tile η}

theorem measurable_strips (F : Family tile η) : MeasurableSet (strips F) :=
  F.keys.measurableSet_biUnion fun _ _ => measurable_strip ..

theorem PrivateStrips.nonneg_key (f : PrivateStrips F) (c : PlaneCover tile)
    (hk : k ∈ F.keys) : 0 ≤ -k.area tile (F.mid k) (F.width k) := by
  have h := (f k hk).jump c (F.valid k hk) 0
  have pos : 0 ≤ F.width k ^ 2 * k.jump tile 0 := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  linarith only [h, pos]

theorem PrivateStrips.nonneg (f : PrivateStrips F) (c : PlaneCover tile) : 0 ≤ overlapArea F := by
  rw [overlapArea, Family.total, ← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun _ hk => f.nonneg_key c hk

theorem PrivateStrips.volume_eq (f : PrivateStrips F) (c : PlaneCover tile) :
    volume (strips F) = ENNReal.ofReal (overlapArea F) := by
  have dis : (F.keys : Set (Contact ι)).PairwiseDisjoint
      (fun k => intersectionStrip k tile (F.mid k) (F.width k)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ hp hq => ne (strip_unique (f i hi) (F.valid i hi)
      (F.valid j hj) hp hq)
  rw [strips, measure_biUnion_finset dis (fun _ _ => measurable_strip ..), overlapArea,
    Family.total, ← Finset.sum_neg_distrib, ENNReal.ofReal_sum_of_nonneg
      (fun _ hk => f.nonneg_key c hk)]
  exact Finset.sum_congr rfl fun k hk => (f k hk).volume_eq c (F.valid k hk)

theorem PrivateStrips.jump_le (f : PrivateStrips F) (c : PlaneCover tile)
    {u : ℝ} (pu : 0 ≤ u) (long : ∀ k ∈ F.keys, u ≤ F.width k) (δ : ℝ) :
    u ^ 2 * F.jumps δ ≤ 2 * overlapArea F := by
  rw [overlapArea, Family.total, ← Finset.sum_neg_distrib, Family.jumps,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pu (long k hk) 2)
      (abs_nonneg _)).trans ((f k hk).jump c (F.valid k hk) δ)

theorem PrivateStrips.disjoint {α : Type*} (f : PrivateStrips F) (W : Windows α)
    (slabs : ∀ k ∈ F.keys, ∃ i t, SlabUse W tile k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W tile k) : Disjoint (strips F) (strips G) := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨k, hk, pk⟩ := mem_iUnion₂.mp hp
  obtain ⟨j, hj, pj⟩ := mem_iUnion₂.mp hq
  obtain rfl := strip_unique (f k hk) (F.valid _ hk) (G.valid _ hj) pk pj
  obtain ⟨_, _, s⟩ := slabs _ hk
  exact s.excludes (smooth _ hj)

theorem strips_exceptional {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}
    (hl : 0 ≤ L) (D : Family (complete t L) η) : strips D ⊆ exceptional t L := by
  intro p hp
  obtain ⟨k, hk, pk⟩ := mem_iUnion₂.mp hp
  exact complete_overlaps t hl (D.valid k hk).distinct (strip_pair (D.valid k hk) pk).2

end SquarePacking.SquareCovering.Sharp
