module

public import SquarePacking.CubePacking.Seventeen.Patch.Long
public import SquarePacking.CubePacking.Seventeen.Incidence
public import SquarePacking.CubePacking.Seventeen.Patch.Oblique

/-! # From the oblique and vertical chords to the three short segments -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open TwentyTwo

noncomputable section
open Nineteen Patch

variable {R : Mat} {x y z t u v : ℝ}

private theorem interval {a b : ℝ} (ha : Inside R u v a) (hb : Inside R u v b)
    (ht : a ≤ t) (ht' : t ≤ b) : Inside R u v t := by
  intro j
  have h₁ := abs_le.mp (ha j)
  have h₂ := abs_le.mp (hb j)
  rw [abs_le]
  rcases le_total 0 (R 2 j) with hp | hp
  · constructor <;> linarith only [h₁.1, h₂.2, mul_le_mul_of_nonneg_left ht hp,
      mul_le_mul_of_nonneg_left ht' hp]
  · constructor <;> linarith only [h₁.2, h₂.1, mul_le_mul_of_nonpos_left ht hp,
      mul_le_mul_of_nonpos_left ht' hp]

def Offset (R : Mat) (i : Axis) (x : ℝ) : Prop := |x| ≤ margin R i ∨ |x| ≤ 1 / 5

theorem off (hr : IsFrame R) {i : Axis} (hx : 2 / 5 ≤ x) (hw : x ≤ 1 / 2 + margin R i) :
    Offset R i (x - 3 / 5) := by
  rcases le_total (1 / 2) x with h | h
  · exact .inl (offset_six hr h hw)
  · right
    rw [abs_le]
    constructor <;> linarith

theorem short (hr : IsFrame R) (hu : |u| ≤ margin R 0) (hv : Offset R 1 v)
    (ht : |t| ≤ 3 / 10) : Inside R u v t := by
  rcases hv with h | h
  · exact boxZ hr hu h ht
  · apply inside_disk_393 hr hu
    linarith only [sq_within (abs_le.mp h).1 (abs_le.mp h).2,
      sq_within (abs_le.mp ht).1 (abs_le.mp ht).2]

theorem outer_line (hr : IsFrame R) (hu : |u| ≤ margin R 0) (hv : Offset R 1 v)
    (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) (hm : ¬ Inside R u v (z - 3 / 5))
    (ht : |t| ≤ 93 / 500) : Inside R u v (z - t) := by
  have h₁ : 0 ≤ z + 57 / 250 := by linarith
  have h₂ : z + 57 / 250 ≤ 207 / 250 := by linarith
  have tip : Inside R u v (z + 57 / 250) := by
    rw [show z - 3 / 5 = z + 57 / 250 - 207 / 250 by ring] at hm
    rcases hv with h | h
    · exact (sharp_chord_hits hr hu h h₁ h₂ sharp_bounds.1).resolve_right hm
    · exact (long_chord_hits hr hu h h₁ h₂).resolve_right hm
  exact interval (short hr hu hv (t := -(3 / 10)) (by norm_num)) tip
    (by linarith [(abs_le.mp ht).2]) (by linarith [(abs_le.mp ht).1])

private theorem base_high (hr : IsFrame R) (hu : |u| ≤ margin R 0) (hv : |v| ≤ margin R 1)
    (hn : 0 ≤ v) (hz : 0 ≤ z) (hz' : z ≤ 3 / 10)
    (hm : ¬ Inside R u (v - 1 / 10) (z - 3 / 5)) (ht : |t| ≤ 7 / 40) :
    Inside R u v (z - t) := by
  have hv' := (abs_of_nonneg hn).symm.trans_le hv
  have hoff : Offset R 1 (v - 1 / 10) := by
    left
    rw [abs_le]
    constructor <;> linarith [margin_tenth hr 1]
  rcases le_total (z - t) 0 with h | h
  · exact boxZ hr hu hv (by rw [abs_le]; constructor <;> linarith [(abs_le.mp ht).2])
  by_contra miss
  have hl : z - t ≤ 1 / 2 := by linarith [(abs_le.mp ht).1]
  have hh := (sharp_chord_hits hr hu hv h (show z - t ≤ 31 / 40 by linarith)
    (by linarith only [sharp_bounds.1])).resolve_left miss
  have ob := Oblique.hit hr hu hn hv' h hl miss
  have top : Inside R u (v - 1 / 10) (z - t - 31 / 40) := by
    intro j
    have a := abs_le.mp (hh j)
    have b := abs_le.mp (ob j)
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]
  exact hm (interval top (short hr hu hoff (t := 0) (by norm_num))
    (by linarith [(abs_le.mp ht).1]) (by linarith))

/-- The central edge and its two translates, in reflected coordinates. -/
structure Lines (R : Mat) (x y z : ℝ) : Prop where
  edge : ∀ t : ℝ, |t| ≤ 7 / 40 → Inside R (x - 1 / 2) (y - 1 / 2) (z - t)
  first : ∀ t : ℝ, |t| ≤ 93 / 500 → Inside R (x - 3 / 5) (y - 1 / 2) (z - t)
  second : ∀ t : ℝ, |t| ≤ 93 / 500 → Inside R (x - 1 / 2) (y - 3 / 5) (z - t)

variable (o : Ordered R x y z) (hy : 2 / 5 ≤ y)
include o hy

private theorem offsets :
    |x - 1 / 2| ≤ margin R 0 ∧ |y - 1 / 2| ≤ margin R 1 ∧
    Offset R 0 (x - 3 / 5) ∧ Offset R 1 (y - 3 / 5) :=
  ⟨half_offset o.frame (by linarith only [hy, o.yx]) o.wallX,
    half_offset o.frame (by linarith) o.wallY, off o.frame (hy.trans o.yx) o.wallX,
    off o.frame hy o.wallY⟩

omit o hy in
private theorem swap {i j : Axis} (h : Equiv.swap (0 : Axis) 1 i = j)
    (hp : |u| ≤ margin R j) : |u| ≤ margin (xy R) i := by
  rw [xy, margin_perm, h]
  exact hp

theorem height (hz : z ≤ 1 / 2) (miss : ¬ OtherShifts R x y z) : z < 3 / 10 := by
  obtain ⟨a,b,c,d⟩ := offsets o hy
  by_contra! ht
  have hn : |z - 3 / 5| ≤ 3 / 10 := by rw [abs_le]; constructor <;> linarith
  apply miss
  refine ⟨short o.frame a d hn, inside_xy.mp ?_⟩
  exact short (o.frame.reindex _ _) (swap (by decide) b) (c.imp_left (swap (by decide))) hn

theorem large (hz : z ≤ 3 / 10)
    (hm : ¬ Inside R (x - 3 / 5) (y - 1 / 2) (z - 3 / 5))
    (hn : ¬ Inside R (x - 1 / 2) (y - 3 / 5) (z - 3 / 5)) :
    Lines R x y z := by
  obtain ⟨a,b,c,d⟩ := offsets o hy
  have h : z ≤ 1 / 2 := by linarith
  have r : IsFrame (xy R) := o.frame.reindex _ _
  have b' : |y - 1 / 2| ≤ margin (xy R) 0 := swap (by decide) b
  have c' : Offset (xy R) 1 (x - 3 / 5) := c.imp_left (swap (by decide))
  refine ⟨?_, fun t ht => inside_xy.mp (outer_line r b' c' o.pos h
    (fun he => hm (inside_xy.mp he)) ht), fun t ht => outer_line o.frame a d o.pos h hn ht⟩
  intro t ht
  rcases le_total (1 / 2) x with hx | hx
  · apply inside_xy.mp
    exact base_high r b' (swap (by decide) a) (by linarith) o.pos hz
      (fun he => hm (inside_xy.mp (by rwa [show x - 1 / 2 - 1 / 10 = x - 3 / 5 by ring] at he)))
      ht
  apply inside_ball o.frame
  have h₁ := sq_within (x := x - 1 / 2) (r := 1 / 10)
    (by linarith only [hy,o.yx]) (by linarith)
  have h₂ := sq_within (x := y - 1 / 2) (r := 1 / 10)
    (by linarith) (by linarith only [hx,o.yx])
  have h₃ := sq_within (x := z - t) (r := 19 / 40)
    (by linarith only [o.pos, (abs_le.mp ht).2]) (by linarith only [hz, (abs_le.mp ht).1])
  linarith only [h₁,h₂,h₃]

end

end SquarePacking.CubePacking.Seventeen.EdgeSegments
