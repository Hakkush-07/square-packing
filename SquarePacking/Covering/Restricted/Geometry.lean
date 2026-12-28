module

public import SquarePacking.Covering.Restricted.Bands
public import SquarePacking.Finite.StrictCover

/-! # Pulling directional claims back to a smaller board

Use the two unit normals in the principal frame for compatible
selectors. Even without a compatible point, the two coordinate
directions localize the whole test in an axis-parallel patch.
-/

@[expose] public section
noncomputable section

open Set
open SquarePacking.Finite.Selector

namespace SquarePacking.Covering.Directional

def project (p v : Point) := p.1 * v.1 + p.2 * v.2

def first (t : ℝ) : Point := (Real.cos t, Real.sin t)
def second (t : ℝ) : Point := (-Real.sin t, Real.cos t)

/-- One point works for both normals at every allowed tilt. -/
def Agrees (f : Point → ℝ) (p : Point) (ε δ : ℝ) : Prop :=
  ∀ θ : Real.Angle, sine θ ≤ ε →
    |f (first (θ.toReal / 4)) - project p (first (θ.toReal / 4))| ≤ δ ∧
    |f (second (θ.toReal / 4)) - project p (second (θ.toReal / 4))| ≤ δ

def shift (a : ℝ) (t : UnitSquare) : UnitSquare :=
  ⟨(a * t.center.1, a * t.center.2), t.canonical.angle⟩

def pull (a : ℝ) (p : Point) : Point := (p.1 / a, p.2 / a)

def patch (f : Point → ℝ) (a ε : ℝ) : Set Point :=
  Icc (f (1, 0) / a - (1 + ε)) (f (1, 0) / a + (1 + ε)) ×ˢ
  Icc (f (0, 1) / a - (1 + ε)) (f (0, 1) / a + (1 + ε))

variable {a ε δ L : ℝ} {t : UnitSquare} {f : Point → ℝ} {p : Point}

private theorem pull_mem (ha : 1 ≤ a) (h : |((shift a t).coord p).1| ≤ a / 2)
    (h' : |((shift a t).coord p).2| ≤ a / 2) : pull a p ∈ t.closedTile := by
  have pos : 0 < a := by linarith
  have eq : t.canonical.coord (pull a p) = pull a ((shift a t).coord p) := by
    ext <;> simp only [UnitSquare.coord, shift, pull, UnitSquare.canonical] <;> field_simp
  have shrink {x : ℝ} (hx : |x| ≤ a / 2) : x / a ∈ Icc (-(1 / 2)) (1 / 2) := by
    rw [mem_Icc, le_div_iff₀ pos, div_le_iff₀ pos]
    constructor <;> linarith [abs_le.mp hx]
  rw [← t.closedTile_canonical, UnitSquare.closedTile, mem_preimage, eq]
  exact ⟨shrink h, shrink h'⟩

private theorem inside (ha : 1 ≤ a) (h : p ∈ (shift a t).closedTile) :
    pull a p ∈ t.closedTile := by
  apply pull_mem ha <;> rw [abs_le] <;> constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem legal (ha : 1 ≤ a) (fit : t.closedTile ⊆ board (L / a)) :
    (shift a t).closedTile ⊆ board L := by
  have pos : 0 < a := by linarith
  intro x hx
  have lift {v : ℝ} (h : v / a ∈ Ioo 0 (L / a)) : v ∈ Ioo 0 L :=
    ⟨(div_pos_iff_of_pos_right pos).mp h.1, (div_lt_div_iff_of_pos_right pos).mp h.2⟩
  have h := fit (inside ha hx)
  exact ⟨lift h.1, lift h.2⟩

private theorem localize {q : UnitSquare} (claim : matchesProjections f q) (v : Point)
    (g : Point → ℝ) (eq : ∀ x, g x = project x v - project q.center v)
    (bound : ∀ x ∈ q.closedTile, |g x| ≤ 1 / 2) (close : |f v - project p v| ≤ δ) :
    |g p| ≤ (1 + 2 * δ) / 2 := by
  obtain ⟨⟨x, hx, low⟩, ⟨y, hy, high⟩⟩ := claim v
  change project x v ≤ f v at low
  change f v ≤ project y v at high
  rw [eq, abs_le]
  have lo := (abs_le.mp (bound x hx)).1
  have hi := (abs_le.mp (bound y hy)).2
  rw [eq] at lo hi
  constructor <;> linarith [abs_le.mp close]

theorem compatible (hd : 0 ≤ δ) (angle : sine (orientation t.angle) ≤ ε)
    (good : Agrees f p ε δ) (claim : matchesProjections f (shift (1 + 2 * δ) t)) :
    pull (1 + 2 * δ) p ∈ t.closedTile := by
  let q := shift (1 + 2 * δ) t
  obtain ⟨one, two⟩ := good _ angle
  apply pull_mem (by linarith)
  · exact localize claim (first q.angle) (fun x => (q.coord x).1)
      (fun x => by simp only [project, first, UnitSquare.coord]; ring)
      (fun _ h => abs_le.mpr h.1) one
  · exact localize claim (second q.angle) (fun x => (q.coord x).2)
      (fun x => by simp only [project, second, UnitSquare.coord]; ring)
      (fun _ h => abs_le.mpr h.2) two

private theorem extent (angle : sine (orientation t.angle) ≤ ε) (h : p ∈ t.closedTile) :
    |p.1 - t.center.1| ≤ (1 + ε) / 2 ∧ |p.2 - t.center.2| ≤ (1 + ε) / 2 := by
  let u := (t.canonical.coord p).1
  let v := (t.canonical.coord p).2
  have mem : p ∈ t.canonical.closedTile := by simpa using h
  have c {x : ℝ} (hx : |x| ≤ 1 / 2) : |x * Real.cos t.canonical.angle| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hx
  have s {x : ℝ} (hx : |x| ≤ 1 / 2) : |x * Real.sin t.canonical.angle| ≤ ε / 2 := by
    rw [abs_mul, div_eq_mul_one_div ε, mul_comm ε]
    exact mul_le_mul hx angle (abs_nonneg _) (by norm_num)
  have hu : |u| ≤ 1 / 2 := abs_le.mpr mem.1
  have hv : |v| ≤ 1 / 2 := abs_le.mpr mem.2
  have eq : t.canonical.verticalLine u v = p := t.canonical.verticalLine_coord p
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [UnitSquare.verticalLine] at x y
  change t.center.1 + _ - _ = _ at x
  change t.center.2 + _ + _ = _ at y
  constructor
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (c hu), abs_le.mp (s hv)]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (s hu), abs_le.mp (c hv)]

theorem exceptional (ha : 1 ≤ a) (angle : sine (orientation t.angle) ≤ ε)
    (claim : matchesProjections f (shift a t)) : t.closedTile ⊆ patch f a ε := by
  have pos : 0 < a := by linarith
  intro x hx
  have h := extent angle hx
  have ext' (p) (hp : p ∈ (shift a t).closedTile) := extent angle (inside ha hp)
  obtain ⟨⟨u, hu, lo⟩, ⟨v, hv, hi⟩⟩ := claim (1, 0)
  obtain ⟨⟨w, hw, low⟩, ⟨z, hz, high⟩⟩ := claim (0, 1)
  simp only [mul_one, mul_zero, add_zero, zero_add] at lo hi low high
  have first (p) (hp : p ∈ (shift a t).closedTile) :
      |p.1 / a - t.center.1| ≤ (1 + ε) / 2 := (ext' p hp).1
  have second (p) (hp : p ∈ (shift a t).closedTile) :
      |p.2 / a - t.center.2| ≤ (1 + ε) / 2 := (ext' p hp).2
  constructor
  · constructor <;> linarith [abs_le.mp h.1, abs_le.mp (first u hu), abs_le.mp (first v hv),
      div_le_div_of_nonneg_right lo pos.le, div_le_div_of_nonneg_right hi pos.le]
  · constructor <;> linarith [abs_le.mp h.2, abs_le.mp (second w hw), abs_le.mp (second z hz),
      div_le_div_of_nonneg_right low pos.le, div_le_div_of_nonneg_right high pos.le]

end SquarePacking.Covering.Directional
