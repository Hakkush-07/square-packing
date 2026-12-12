module

public import SquarePacking.Finite.Goebel.Elbow
public import SquarePacking.Finite.Goebel.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local obstruction from two staircases and a diagonal row -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real Set

/-- Express a tile in the opposite corner's coordinate system. -/
def halfTurn (s : UnitSquare) : UnitSquare := ⟨-s.center, s.angle⟩

theorem halfTurn_mem {s : UnitSquare} {p : Point} (h : -p ∈ s.openTile) :
    p ∈ (halfTurn s).openTile := by
  have he : s.coord (-p) = -((halfTurn s).coord p) := by
    ext <;> simp only [halfTurn, UnitSquare.coord, Prod.fst_neg, Prod.snd_neg] <;> ring
  simp only [UnitSquare.openTile, mem_preimage, he, mem_prod, mem_Ioo, Prod.fst_neg,
    Prod.snd_neg] at h ⊢
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Two elbows in a box of side `L` with freely chosen lower corner, and `b`
central tiles. The northeast elbow is recorded in coordinates `(-x, -y)`.
Only disjointness and containment involving the selected chords are required. -/
structure Configuration (i j b k : ℕ) (L : ℝ) where
  corner : Point
  p₀ : Point
  q₀ : Point
  positive : 1 ≤ b
  xstep : q₀.1 - p₀.1 = b * (√2 / 2)
  ystep : q₀.2 - p₀.2 = b * (√2 / 2)
  sw : Elbow i j corner p₀
  ne : Elbow (j + k) (i + k) (-(corner + (L, L))) (-q₀)
  tiles : Fin b → UnitSquare
  row : ∀ t, Central (tiles t) p₀ q₀
  apart : Pairwise fun u v => Disjoint (tiles u).openTile (tiles v).openTile
  left : ∀ t, Disjoint sw.tile.openTile (tiles t).openTile
  right : ∀ t, Disjoint ne.tile.openTile (halfTurn (tiles t)).openTile

variable {i j b k : ℕ} {L : ℝ} (C : Configuration i j b k L)

theorem Configuration.diagonal : Diagonal C.sw.vertex (-C.ne.vertex) C.p₀ C.q₀ b := by
  refine ⟨C.positive, C.xstep, C.ystep, C.sw.near_vertex, ?_⟩
  have h := C.ne.near_vertex
  simp only [Near, Prod.fst_neg, Prod.snd_neg] at h ⊢
  linarith only [h]

private theorem diagonal_algebra {x y u v c h : ℝ} (hc : 0.7 ≤ c)
    (hx : c - 0.13 ≤ x) (hy : c - 0.13 ≤ y)
    (hl : 2 * c ^ 2 ≤ x ^ 2 + y ^ 2)
    (ux : x = h - u) (vy : y = h - v)
    (cone : |u - v| ≤ 2 * (u + v)) (small : h ≤ c) :
    h = c ∧ u + v = 0 := by
  have ht : 0 ≤ u + v := by linarith [abs_nonneg (u - v)]
  have margin : 1 ≤ 4 * h - 5 * (u + v) := by linarith
  have hsq := sq_le_sq' (abs_le.mp cone).1 (abs_le.mp cone).2
  have hlen : 2 * (x ^ 2 + y ^ 2) ≤ 4 * h ^ 2 - (u + v) := by
    rw [ux, vy]
    linarith only [hsq, mul_le_mul_of_nonneg_right margin ht]
  have hnonneg : 0 ≤ h := by linarith
  have e := pow_le_pow_left₀ hnonneg small 2
  have hs : h ^ 2 = c ^ 2 := by linarith
  exact ⟨by nlinarith, by linarith⟩

/-- A side no larger than the nominal side forces equality and leaves zero
total inward displacement of the staircase vertices. -/
theorem Configuration.rigid
    (h : L ≤ i + (j : ℝ) + 2 + k + b * (√2 / 2)) :
    L = i + (j : ℝ) + 2 + k + b * (√2 / 2) ∧
      C.sw.dx + C.ne.dx + (C.sw.dy + C.ne.dy) = 0 := by
  let D := C.diagonal
  have len := D.length_sq C.tiles C.row C.apart
    (fun t => C.sw.outside (C.left t))
    (fun t h => C.ne.outside (C.right t) (halfTurn_mem h))
  have sq : 2 * ((b : ℝ) * (√2 / 2)) ^ 2 = (b : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [← sq] at len
  have hc : |C.sw.dx + C.ne.dx - (C.sw.dy + C.ne.dy)| ≤
      2 * (C.sw.dx + C.ne.dx + (C.sw.dy + C.ne.dy)) := by
    rw [abs_le]
    obtain ⟨u, v⟩ := abs_le.mp C.sw.cone.2
    obtain ⟨w, z⟩ := abs_le.mp C.ne.cone.2
    constructor <;> linarith only [u, v, w, z]
  have a := D.left.coords (by norm_num)
  have d := D.right.coords (by norm_num)
  obtain ⟨h₁, h₂⟩ := diagonal_algebra (h := L - (i + (j : ℝ) + 2 + k))
    D.horizontal
    (by linarith only [(abs_le.mp a.1).2, (abs_le.mp d.1).1, C.xstep])
    (by linarith only [(abs_le.mp a.2).2, (abs_le.mp d.2).1, C.ystep])
    len (by simp only [Elbow.dx, Prod.fst_neg, Prod.fst_add, Nat.cast_add]; ring)
    (by simp only [Elbow.dy, Prod.snd_neg, Prod.snd_add, Nat.cast_add]; ring)
    hc (by linarith only [h])
  exact ⟨by linarith only [h₁], h₂⟩

/-- At the minimum side the two pivot tiles retain their positions relative
to the box and both are axis-parallel. -/
theorem Configuration.pivots
    (h : L = i + (j : ℝ) + 2 + k + b * (√2 / 2)) :
    (C.sw.dx = 0 ∧ C.sw.dy = 0 ∧ C.sw.tile.angle = 0) ∧
    (C.ne.dx = 0 ∧ C.ne.dy = 0 ∧ C.ne.tile.angle = 0) := by
  have ht := (C.rigid h.le).2
  have h₁ := (abs_nonneg _).trans C.sw.cone.2
  have h₂ := (abs_nonneg _).trans C.ne.cone.2
  exact ⟨C.sw.pinned (by linarith only [ht, h₁, h₂]), C.ne.pinned (by linarith only [ht, h₁, h₂])⟩

/-- Local lower bound for two staircase elbows and a row of diagonal tiles.
There are `i` and `j` predecessors in the southwest legs, and `k` extra
layers extend both northeast legs. The proof allows the box to translate. -/
theorem side_lower (C : Configuration i j b k L) :
    i + (j : ℝ) + 2 + k + b * (√2 / 2) ≤ L := by
  by_contra! h
  exact h.ne (C.rigid h.le).1

end SquarePacking.Goebel
