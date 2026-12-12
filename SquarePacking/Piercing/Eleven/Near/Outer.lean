module

public import SquarePacking.Piercing.Eleven.Near.Projection
import SquarePacking.CubePacking.Geometry.DiskBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nearly diagonal axis with one outer coordinate -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Eleven

open SquarePacking.CubePacking.TwentyTwo Near

variable {R : Mat} {i : Axis}

/-- When the normal is almost parallel to x, the wall bound absorbs
a transverse displacement of norm at most half its x component. -/
private theorem wall_projection (hr : IsFrame R) {x u v : ℝ} (hx : |x| ≤ margin R 0)
    (hd : 4 * (u ^ 2 + v ^ 2) ≤ R 0 i ^ 2) :
    |slab R x u v i| ≤ 1 / 2 := by
  obtain ⟨k, l, hik, hkl, hli⟩ := other_axes i
  have row := hr.row_sq 0
  rw [sum_three hik hkl hli] at row
  have col := hr.col_sq i
  rw [Fin.sum_univ_three] at col
  have hab : R 1 i ^ 2 + R 2 i ^ 2 ≤ (|R 0 k| + |R 0 l|) ^ 2 := by
    nlinarith only [row, col, sq_abs (R 0 k), sq_abs (R 0 l),
      mul_nonneg (abs_nonneg (R 0 k)) (abs_nonneg (R 0 l))]
  have tr : 2 * |R 1 i * u + R 2 i * v| ≤ |R 0 i| * (|R 0 k| + |R 0 l|) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith only [mul_le_mul hd hab (by positivity) (sq_nonneg _),
      sq_nonneg (R 1 i * v - R 2 i * u)]
  rw [slab, add_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  rw [margin, width, sum_three hik hkl hli] at hx
  nlinarith only [tr, mul_le_mul_of_nonneg_left hx (abs_nonneg (R 0 i)),
    sq_nonneg (1 - |R 0 i|)]

/-- Missing both vertices confines the sharp chord to the gap. Moving
0.077 in either direction from the projected midpoint stays on the chord. -/
private theorem chord_slack (hr : IsFrame R) {x U V g t : ℝ} (hg : g < 0.50064)
    (hx : |x| ≤ margin R 0) (hu : |U| < 0.037) (hv : |V| ≤ g)
    (vertices : ∀ s : ℝ, |s| = g → ¬ Inside R x U (V-s)) (ht : |t| = g/2) (k : Axis) :
    |slab R x U (V-t) k| + 0.077 * |R 2 k| ≤ 1 / 2 := by
  have hm : |U| ≤ margin R 1 := by linarith only [hu, (hr.margin_bounds 1).1]
  have hc : Inside R x U 0 := inside_inner hr hx hm (by simpa using hr.margin_nonneg 2)
  obtain ⟨a, ha, hi⟩ := chord_interval_of_hits (H := sharpLength) (by linarith [sharp_bounds.1])
    hc (fun _ h h' => sharp_chord_hits hr hx hm h h' le_rfl)
  obtain ⟨hl, hh⟩ := abs_le.mp hv
  have hg₀ := (abs_nonneg _).trans hv
  have lo : V-g < a := by
    by_contra! h
    exact vertices g (abs_of_nonneg hg₀) (hi _ ⟨h, by linarith only [ha.2, hh]⟩)
  have up : a + sharpLength < V+g := by
    by_contra! h
    apply vertices (-g) (by rw [abs_neg, abs_of_nonneg hg₀])
    rw [sub_neg_eq_add]
    exact hi _ ⟨by linarith only [ha.1, hl], h⟩
  obtain ⟨htl, hth⟩ := abs_le.mp ht.le
  have hit {z : ℝ} (hz : |z| ≤ 0.077) : |slab R x U (V-t+z) k| ≤ 1 / 2 := by
    obtain ⟨hzl, hzh⟩ := abs_le.mp hz
    exact hi _ (by constructor <;> linarith only [lo, up, hg, htl, hth, hzl, hzh,
      sharp_bounds.1]) k
  have h₁ := abs_le.mp (hit (by norm_num : |(0.077 : ℝ)| ≤ 0.077))
  have h₂ := abs_le.mp (hit (by norm_num : |(-0.077 : ℝ)| ≤ 0.077))
  unfold slab at *
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- On the outer face the projected midpoint has enough chord slack
for the remaining normal displacement, except in the wall case. -/
theorem near_outer (hr : IsFrame R) {j : Axis} (hn : 0.9987 < |R 1 j|)
    {x U V g : ℝ} (hg : 0.5 < g) (hg' : g < 0.50064) (hx : |x| ≤ margin R 0)
    (hu : |U| < 0.037) (hv : |V| ≤ g)
    (vertices : ∀ s : ℝ, |s| = g → ¬ Inside R x U (V-s))
    {n t : ℝ} (hn' : |n| = g/2) (ht : |t| = g/2) : Inside R x (U-n) (V-t) := by
  have hV : |V| < 0.128 := by
    by_contra! h
    obtain ⟨s, hs, he⟩ := endpoint hv
    have hb : |V-s| ≤ 0.373 := by linarith
    apply vertices s hs
    apply CubePacking.Nineteen.inside_disk_393 hr hx
    linarith only [Near.sq_le hu.le, Near.sq_le hb]
  have hu' : |U-n| ≤ 0.288 := by linarith only [abs_sub U n, hn', hg', hu]
  have hv' : |V-t| ≤ 0.379 := by linarith only [abs_sub V t, ht, hg', hV]
  intro k
  by_cases hk : k = j
  · subst k
    apply axis_bound hr hn (by linarith only [hu'])
    linarith only [Near.sq_le (hx.trans (hr.margin_bounds 0).2), Near.sq_le hv']
  have hsmall := small_component hr hn hk
  rcases le_total |R 2 k| 0.17 with h | h
  · apply wall_projection hr hx
    have hc := hr.col_sq k
    rw [Fin.sum_univ_three] at hc
    linarith only [hc, Near.sq_le h, Near.sq_le hsmall, Near.sq_le hu', Near.sq_le hv']
  · have hslack := chord_slack hr hg' hx hu hv vertices ht k
    change |slab R x (U-n) (V-t) k| ≤ 1/2
    rw [show slab R x (U-n) (V-t) k = slab R x U (V-t) k - R 1 k * n by unfold slab; ring]
    apply (abs_sub ..).trans
    rw [abs_mul]
    have hb : |n| ≤ 0.251 := by linarith
    linarith only [hslack, h, mul_le_mul hsmall hb (abs_nonneg _) (by norm_num)]

end SquarePacking.Piercing.Eleven
