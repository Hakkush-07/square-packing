module

public import SquarePacking.Finite.SevenDeletions.Charge
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Separating projections for tiles with disjoint interiors

A separating line can be chosen with an oblique normal or with one of the
two positive coordinate normals, allowing an exchange of the two tiles.
The distinction matters for fields supported on horizontal and vertical lines.
-/

@[expose] public section
noncomputable section

open Set Real

namespace SquarePacking.Finite.SevenDeletions.Projection

def coord (v p : Point) : ℝ := p.1 * v.1 + p.2 * v.2

def radius (θ : ℝ) (v : Point) : ℝ :=
  (|cos θ * v.1 + sin θ * v.2| + |cos θ * v.2 - sin θ * v.1|) / 2

def lower (q : UnitSquare) (v : Point) := coord v q.center - radius q.angle v
def upper (q : UnitSquare) (v : Point) := coord v q.center + radius q.angle v

private theorem extremum (a : ℝ) :
    ∃ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), u * a = |a| / 2 := by
  rcases le_total 0 a with h | h
  · exact ⟨1/2, by norm_num, by rw [abs_of_nonneg h]; ring⟩
  · exact ⟨-(1/2), by norm_num, by rw [abs_of_nonpos h]; ring⟩

theorem endpoints (q : UnitSquare) (v : Point) :
    IsLeast (coord v '' q.closedTile) (lower q v) ∧
    IsGreatest (coord v '' q.closedTile) (upper q v) := by
  let a := cos q.angle * v.1 + sin q.angle * v.2
  let b := cos q.angle * v.2 - sin q.angle * v.1
  have eval (x y) : coord v (q.verticalLine x y) = coord v q.center + x*a + y*b := by
    simp only [coord, UnitSquare.verticalLine, a, b]
    ring
  have bound {x : ℝ} (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) (z : ℝ) : |x*z| ≤ |z| / 2 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right (abs_le.mpr hx : |x| ≤ 1/2) (abs_nonneg z)]
  have both (p : Point) (hp : p ∈ q.closedTile) : coord v p ∈ Icc (lower q v) (upper q v) := by
    have hx := abs_le.mp (bound hp.1 a)
    have hy := abs_le.mp (bound hp.2 b)
    have eq := eval (q.coord p).1 (q.coord p).2
    rw [q.verticalLine_coord] at eq
    change coord v p ∈ Icc (coord v q.center - (|a| + |b|)/2) (coord v q.center + (|a| + |b|)/2)
    constructor <;> linarith
  obtain ⟨x, hx, ex⟩ := extremum a
  obtain ⟨y, hy, ey⟩ := extremum b
  refine ⟨⟨⟨q.verticalLine (-x) (-y), ?_, ?_⟩, ?_⟩, ⟨⟨q.verticalLine x y, ?_, ?_⟩, ?_⟩⟩
  · simp only [UnitSquare.closedTile, mem_preimage, q.coord_verticalLine, mem_prod, mem_Icc]
    constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [eval, neg_mul, neg_mul, ex, ey]
    change _ = coord v q.center - (|a| + |b|)/2
    ring
  · rintro _ ⟨p, hp, rfl⟩
    exact (both p hp).1
  · simpa only [UnitSquare.closedTile, mem_preimage, q.coord_verticalLine, mem_prod]
      using And.intro hx hy
  · rw [eval, ex, ey]
    change _ = coord v q.center + (|a| + |b|)/2
    ring
  · rintro _ ⟨p, hp, rfl⟩
    exact (both p hp).2

theorem mem {q : UnitSquare} {p : Point} (hp : p ∈ q.closedTile) (v : Point) :
    coord v p ∈ Icc (lower q v) (upper q v) :=
  ⟨(endpoints q v).1.2 (mem_image_of_mem _ hp), (endpoints q v).2.2 (mem_image_of_mem _ hp)⟩

theorem claim {F : Field} {q : UnitSquare} {z : Parameter} (hz : z ∈ F.claim q) (v : Point) :
    F.value z v ∈ Icc (lower q v) (upper q v) := by
  obtain ⟨⟨p, hp, h₁⟩, ⟨p', hp', h₂⟩⟩ := hz v
  exact ⟨(mem hp v).1.trans h₁, h₂.trans (mem hp' v).2⟩

def Axis (v : Point) : Prop := v = (1, 0) ∨ v = (0, 1)

theorem contained {q : UnitSquare} {L : ℝ} :
    q.closedTile ⊆ rect L L ↔ ∀ v, Axis v → 0 ≤ lower q v ∧ upper q v ≤ L := by
  constructor
  · intro h v hv
    obtain ⟨p, hp, ep⟩ := (endpoints q v).1.1
    obtain ⟨r, hr, er⟩ := (endpoints q v).2.1
    rw [← ep, ← er]
    rcases hv with rfl | rfl
    · simpa [coord] using And.intro (h hp).1.1 (h hr).1.2
    · simpa [coord] using And.intro (h hp).2.1 (h hr).2.2
  · intro h p hp
    have axis (v) (hv : Axis v) : coord v p ∈ Icc 0 L :=
      Icc_subset_Icc (h v hv).1 (h v hv).2 (mem hp v)
    exact ⟨by simpa [coord] using axis (1, 0) (.inl rfl),
           by simpa [coord] using axis (0, 1) (.inr rfl)⟩

private theorem order {q r : UnitSquare} {v : Point}
    (h : ∀ p ∈ q.closedTile, ∀ t ∈ r.closedTile, coord v p ≤ coord v t) :
    upper q v ≤ lower r v := by
  obtain ⟨p, hp, ep⟩ := (endpoints q v).2.1
  obtain ⟨t, ht, et⟩ := (endpoints r v).1.1
  rw [← ep, ← et]
  exact h p hp t ht

/-- Orient an axis normal positively, exchanging the tiles if necessary. -/
private theorem axis_order {q r : UnitSquare} (v : Point) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ p ∈ q.closedTile, ∀ t ∈ r.closedTile, coord v p * c ≤ coord v t * c) :
    upper q v ≤ lower r v ∨ upper r v ≤ lower q v := by
  rcases hc.lt_or_gt with hneg | hpos
  · refine .inr (order fun t ht p hp => (mul_le_mul_iff_left₀ (neg_pos.mpr hneg)).mp ?_)
    simpa only [mul_neg, neg_le_neg_iff] using h p hp t ht
  · exact .inl (order fun p hp t ht => (mul_le_mul_iff_left₀ hpos).mp (h p hp t ht))

theorem separate {q r : UnitSquare} (hd : Disjoint q.openTile r.openTile) :
    ∃ v : Point, (Axis v ∨ (v.1 ≠ 0 ∧ v.2 ≠ 0)) ∧
      (upper q v ≤ lower r v ∨ upper r v ≤ lower q v) := by
  have disj : Disjoint (interior q.closedTile) r.closedTile := by
    simpa using hd.closure_right q.isOpen_openTile
  obtain ⟨f, a, hf, hq, hr⟩ := geometric_hahn_banach_of_nonempty_interior
    q.convex_closedTile r.convex_closedTile disj
    (by rw [q.interior_closedTile]; exact ⟨_, q.center_mem_openTile⟩)
    ⟨_, r.openTile_subset_closedTile r.center_mem_openTile⟩
  let v : Point := (f (1, 0), f (0, 1))
  have eval (p : Point) : f p = coord v p := by
    have he : p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) = p := by ext <;> simp
    exact (congrArg f he.symm).trans (by rw [map_add, map_smul, map_smul]; rfl)
  have sep (p) (hp : p ∈ q.closedTile) (t) (ht : t ∈ r.closedTile) :
      coord v p ≤ coord v t := by
    rw [← eval, ← eval]
    exact (hq p hp).trans (hr t ht)
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := by
      intro hy
      apply hf
      apply ContinuousLinearMap.ext
      intro p
      simpa [coord, hx, hy] using eval p
    refine ⟨(0, 1), .inl (.inr rfl), axis_order _ hy ?_⟩
    simpa [coord, hx] using sep
  by_cases hy : v.2 = 0
  · refine ⟨(1, 0), .inl (.inl rfl), axis_order _ hx ?_⟩
    simpa [coord, hy] using sep
  exact ⟨v, .inr ⟨hx, hy⟩, .inl (order sep)⟩

end SquarePacking.Finite.SevenDeletions.Projection
