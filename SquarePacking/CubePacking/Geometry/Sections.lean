module

public import SquarePacking.CubePacking.Geometry.MatrixBounds
public import SquarePacking.CubePacking.Geometry.WallScalar

/-! # Disks in a cube and two missed endpoints on a line -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

def slab (R : Mat) (u v w : ℝ) (j : Axis) := R 0 j * u + R 1 j * v + R 2 j * w

private theorem cauchy_two (a b u v : ℝ) :
    (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
  nlinarith only [sq_nonneg (a * v - b * u)]

theorem inside_ball {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hd : u ^ 2 + v ^ 2 + w ^ 2 ≤ 1 / 4) : Inside R u v w := by
  intro j
  have hc := hr.col_sq j
  rw [Fin.sum_univ_three] at hc
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  nlinarith only [hd, congrArg (fun z : ℝ => z * (u ^ 2 + v ^ 2 + w ^ 2)) hc,
    sq_nonneg (R 0 j * v - R 1 j * u), sq_nonneg (R 0 j * w - R 2 j * u),
    sq_nonneg (R 1 j * w - R 2 j * v)]

/-- A bound on the axial and transverse components of each frame column
gives a disk of radius `r` at any offset at least `e` inside the axial margin. -/
theorem inside_disk_of_coefficients {R : Mat} (hr : IsFrame R) {u v w e r : ℝ}
    (hu : |u| ≤ margin R 0 - e) (hr₀ : 0 ≤ r) (hd : v ^ 2 + w ^ 2 ≤ r ^ 2)
    (coeff : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 →
      a * (2 - 2 * e - a - b) + 2 * r * b ≤ 1) : Inside R u v w := by
  intro j
  let a := |R 0 j|
  let b := Real.sqrt (R 1 j ^ 2 + R 2 j ^ 2)
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b ^ 2 = R 1 j ^ 2 + R 2 j ^ 2 := Real.sq_sqrt (by positivity)
  have hc := hr.col_sq j
  rw [Fin.sum_univ_three] at hc
  have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a]; rw [sq_abs, hb₂]; linarith
  have hcross : |R 1 j * v + R 2 j * w| ≤ b * r := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hb hr₀)).mp
    rw [sq_abs, mul_pow]
    calc
      _ ≤ b ^ 2 * (v ^ 2 + w ^ 2) := by
        rw [hb₂]; exact cauchy_two _ _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  obtain ⟨k, l, hjk, hkl, hlj⟩ := other_axes j
  have hs := hr.row_sq 0
  rw [sum_three hjk hkl hlj] at hs
  have hrow : b ≤ |R 0 k| + |R 0 l| := by
    apply (sq_le_sq₀ hb (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    nlinarith only [hs, hc, hb₂, sq_abs (R 0 k), sq_abs (R 0 l),
      mul_nonneg (abs_nonneg (R 0 k)) (abs_nonneg (R 0 l))]
  have hwidth : a + b ≤ width R 0 := by
    unfold width; rw [sum_three hjk hkl hlj]; dsimp [a]; linarith
  have hrad : 2 * |u| ≤ 2 - 2 * e - a - b := by unfold margin at hu; linarith
  rw [add_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  nlinarith only [coeff a b ha hb hab, hcross, mul_le_mul_of_nonneg_left hrad ha,
    show |R 0 j| = a from rfl]

theorem inside_disk {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hu : |u| ≤ margin R 0) (hd : v ^ 2 + w ^ 2 ≤ 1 / 8) : Inside R u v w := by
  have hd' : v ^ 2 + w ^ 2 ≤ (halfDiagonal / 2) ^ 2 := by nlinarith only [hd, half_sq]
  apply inside_disk_of_coefficients hr (e := 0) (by simpa using hu) (by positivity [half_pos]) hd'
  intro a b _ hb hab
  have hb1 : b ≤ 1 := by nlinarith only [hab, sq_nonneg a, sq_nonneg (b - 1)]
  have half_bound : halfDiagonal ≤ 3 / 4 := by unfold halfDiagonal; linarith only [root_bounds.2.1]
  have hs' : (halfDiagonal - a) * b ≤ (1 - a) ^ 2 := by
    rcases le_total halfDiagonal a with hh | hh
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hh) hb, sq_nonneg (1 - a)]
    · nlinarith only [mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hh),
        sq_nonneg (a - 1 / 2), half_bound]
  nlinarith only [hs']

theorem inside_diamond {R : Mat} (hr : IsFrame R) {u v w : ℝ} (hu : |u| ≤ margin R 0)
    (hvw : |v| + |w| ≤ halfDiagonal / 2) : Inside R u v w := by
  apply inside_disk hr hu
  have hh := (sq_le_sq₀ (add_nonneg (abs_nonneg v) (abs_nonneg w))
    (show 0 ≤ halfDiagonal / 2 by positivity [half_pos])).mpr hvw
  nlinarith only [hh, half_sq, sq_abs v, sq_abs w, mul_nonneg (abs_nonneg v) (abs_nonneg w)]

theorem slab_gap {R : Mat} (hr : IsFrame R) {u v w v' w' : ℝ} (j : Axis)
    (hd : (v - v') ^ 2 + (w - w') ^ 2 ≤ 1) : |slab R u v w j - slab R u v' w' j| ≤ 1 := by
  have hc := hr.col_sq j
  rw [Fin.sum_univ_three] at hc
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  unfold slab
  nlinarith only [cauchy_two (R 1 j) (R 2 j) (v - v') (w - w'),
    mul_le_mul_of_nonneg_left hd (add_nonneg (sq_nonneg (R 1 j)) (sq_nonneg (R 2 j))),
    hc, sq_nonneg (R 0 j)]

private theorem same_side {a b : ℝ} (ha : 1 / 2 < |a|) (hb : 1 / 2 < |b|) (hd : |a - b| ≤ 1) :
    (1 / 2 < a ∧ 1 / 2 < b) ∨ (a < -(1 / 2) ∧ b < -(1 / 2)) := by
  have hh := abs_le.mp hd
  rcases lt_abs.mp ha with h | h <;> rcases lt_abs.mp hb with t | t <;>
    first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

/-- If two missed points have a captured convex combination, their violated constraints differ. -/
theorem distinct_of_between {a b c α β : ℝ} (ha : 1 / 2 < |a|) (hb : 1 / 2 < |b|)
    (hd : |a - b| ≤ 1) (hc : |c| ≤ 1 / 2) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 < α + β) (he : (α + β) * c = α * a + β * b) : False := by
  have hh := abs_le.mp hc
  rcases same_side ha hb hd with h | h
  · have hmin := lt_min h.1 h.2
    nlinarith only [he, mul_lt_mul_of_pos_left hmin hs,
      mul_le_mul_of_nonneg_left (min_le_left a b) hα,
      mul_le_mul_of_nonneg_left (min_le_right a b) hβ,
      mul_le_mul_of_nonneg_left hh.2 hs.le]
  · have hmax := max_lt h.1 h.2
    nlinarith only [he, mul_lt_mul_of_pos_left hmax hs,
      mul_le_mul_of_nonneg_left (le_max_left a b) hα,
      mul_le_mul_of_nonneg_left (le_max_right a b) hβ,
      mul_le_mul_of_nonneg_left hh.1 hs.le]

theorem signed_miss {v : ℝ} (hv : 1 / 2 < |v|) :
    ∃ e : ℝ, |e| = 1 ∧ 1 / 2 < e * v := by
  rcases lt_abs.mp hv with h | h
  · exact ⟨1, by norm_num, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

/-- Elimination of the height from two strict slab violations on opposite sides of zero. -/
theorem two_misses_signed {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) {u v t H : ℝ} (ht : 0 ≤ t) (htH : t ≤ H)
    (hc : Inside R u v 0) (h₁ : 1 / 2 < |slab R u v t j|) (h₂ : 1 / 2 < |slab R u v (t - H) k|) :
    (|R 2 j| + |R 2 k|) / 2 - H * |R 2 j| * |R 2 k| < |R 1 l * u - R 0 l * v| := by
  obtain ⟨e, he, hej⟩ := signed_miss h₁
  obtain ⟨f, hf, hfk⟩ := signed_miss h₂
  have hbase (i : Axis) (g : ℝ) (hg : |g| = 1) : g * (R 0 i * u + R 1 i * v) ≤ 1 / 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul, hg, one_mul]
    simpa using hc i
  have hx : 0 < e * R 2 j := by
    by_contra! hh
    unfold slab at hej
    nlinarith only [hbase j e he, hej, mul_nonpos_of_nonpos_of_nonneg hh ht]
  have hy : f * R 2 k < 0 := by
    by_contra! hh
    unfold slab at hfk
    nlinarith only [hbase k f hf, hfk, mul_nonneg hh (sub_nonneg.mpr htH)]
  let x := |R 2 j|
  let y := |R 2 k|
  have ex : x = e * R 2 j := by simpa [x, abs_mul, he] using abs_of_pos hx
  have fy : y = -(f * R 2 k) := by simpa [y, abs_mul, hf] using abs_of_neg hy
  have xp : 0 < x := ex ▸ hx
  have yp : 0 < y := by rw [fy]; linarith
  let coeff := fun i : Axis => y * e * R i j + x * f * R i k
  have hcoeff (i m : Axis) (hi : i ≠ 2) (hm : (2 : Axis) ≠ m) (hmi : m ≠ i) :
      |coeff i| = |R m l| := by
    have heq : coeff i = -(e * f) * (R i j * R 2 k - R i k * R 2 j) := by
      dsimp [coeff]; rw [ex, fy]; ring
    rw [heq, abs_mul, abs_neg, abs_mul, he, hf, one_mul, one_mul]
    exact hr.minor hi hm hmi hjk hkl hlj
  have hstrict : (x + y) / 2 - H * x * y < coeff 0 * u + coeff 1 * v := by
    have hsum := add_lt_add (mul_lt_mul_of_pos_left hej yp) (mul_lt_mul_of_pos_left hfk xp)
    unfold slab at hsum
    dsimp only [coeff]
    nlinarith only [hsum, congrArg (fun z : ℝ => y * t * z) ex,
      congrArg (fun z : ℝ => x * (t - H) * z) fy]
  have hc₀ := hcoeff 0 1 (by decide) (by decide) (by decide)
  have hc₁ := hcoeff 1 0 (by decide) (by decide) (by decide)
  have hp : coeff 0 * R 0 l + coeff 1 * R 1 l = 0 := by
    have hj := hr.cols j l
    have hk := hr.cols k l
    simp only [Fin.sum_univ_three, hlj.symm, hkl, ↓reduceIte] at hj hk
    dsimp only [coeff]
    rw [ex, fy]
    linear_combination -f * R 2 k * e * hj + e * R 2 j * f * hk
  have hc₀' : coeff 0 ^ 2 = R 1 l ^ 2 := by rw [← sq_abs, hc₀, sq_abs]
  have hc₁' : coeff 1 ^ 2 = R 0 l ^ 2 := by rw [← sq_abs, hc₁, sq_abs]
  have hprod : coeff 0 * coeff 1 = -(R 0 l * R 1 l) := by
    by_cases h : R 0 l = 0
    · rw [h, abs_zero] at hc₁
      rw [abs_eq_zero.mp hc₁, h]
      ring
    apply mul_right_cancel₀ h
    linear_combination coeff 1 * hp - R 1 l * hc₁'
  have heq : |coeff 0 * u + coeff 1 * v| = |R 1 l * u - R 0 l * v| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    linear_combination u ^ 2 * hc₀' + v ^ 2 * hc₁' + 2 * u * v * hprod
  exact hstrict.trans_le ((le_abs_self _).trans_eq heq)

/-- The unsigned version suffices for the half-unit chord bound. -/
theorem two_misses {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) {u v t H : ℝ} (ht : 0 ≤ t) (htH : t ≤ H)
    (hc : Inside R u v 0) (h₁ : 1 / 2 < |slab R u v t j|) (h₂ : 1 / 2 < |slab R u v (t - H) k|) :
    (|R 2 j| + |R 2 k|) / 2 - H * |R 2 j| * |R 2 k| < |R 1 l| * |u| + |R 0 l| * |v| := by
  apply (two_misses_signed hr hjk hkl hlj ht htH hc h₁ h₂).trans_le
  simpa only [abs_mul] using abs_sub (R 1 l * u) (R 0 l * v)

/-- Two missed endpoints at most a unit apart must violate different intrinsic
constraints when their segment contains the point at centre height in the tile.
Both violated constraints have a nonzero vertical component. -/
theorem missed_chord_axes {R : Mat} (hr : IsFrame R) {u v t H : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ H) (hH : H ≤ 1) (hc : Inside R u v 0)
    (h₁ : ¬Inside R u v t) (h₂ : ¬Inside R u v (t - H)) :
    ∃ j k l : Axis, j ≠ k ∧ k ≠ l ∧ l ≠ j ∧ 0 < |R 2 j| ∧ 0 < |R 2 k| ∧
      1 / 2 < |slab R u v t j| ∧ 1 / 2 < |slab R u v (t - H) k| := by
  have hpos : 0 < H := by
    by_contra! hn
    have hz : t = 0 := by linarith only [ht, ht', hn]
    exact h₁ (by rw [hz]; exact hc)
  have hsq : H ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hpos.le hH 2
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R u v t j| := by simpa [Inside, slab] using h₁
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R u v (t - H) k| := by simpa [Inside, slab] using h₂
  have hjk : j ≠ k := by
    rintro rfl
    apply distinct_of_between hj hk (slab_gap hr j (by linarith only [hsq])) (hc j)
      (sub_nonneg.mpr ht') ht (by linarith only [hpos])
    unfold slab
    ring
  obtain ⟨l, hkl, hlj⟩ := remaining_axis hjk
  have pos (i : Axis) (a : ℝ) (he : 1 / 2 < |slab R u v a i|) : 0 < |R 2 i| := by
    apply abs_pos.mpr
    intro hz
    apply he.not_ge
    simpa [slab, hz] using hc i
  exact ⟨j, k, l, hjk, hkl, hlj, pos j t hj, pos k _ hk, hj, hk⟩

/-- A line through the inner box cannot miss both endpoints at this separation. -/
theorem sharp_chord_hits {R : Mat} (hr : IsFrame R) {u v t H : ℝ} (hu : |u| ≤ margin R 0)
    (hv : |v| ≤ margin R 1) (ht : 0 ≤ t) (ht' : t ≤ H) (hH : H ≤ sharpLength) :
    Inside R u v t ∨ Inside R u v (t - H) := by
  have hc := inside_inner hr hu hv (show |(0 : ℝ)| ≤ margin R 2 by simpa using hr.margin_nonneg 2)
  by_contra! h
  obtain ⟨j, k, l, hjk, hkl, hlj, _, _, hj, hk⟩ :=
    missed_chord_axes hr ht ht' (by linarith only [hH, sharp_bounds.2]) hc h.1 h.2
  have hm := two_misses hr hjk hkl hlj ht ht' hc hj hk
  have he := sharp_chord_bound hr hjk hkl hlj
  nlinarith only [hm, he, mul_le_mul_of_nonneg_right hH
    (mul_nonneg (abs_nonneg (R 2 j)) (abs_nonneg (R 2 k))),
    mul_le_mul_of_nonneg_left hu (abs_nonneg (R 1 l)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (R 0 l))]

theorem chord_hits {R : Mat} (hr : IsFrame R) {u v t : ℝ} (hu : |u| ≤ margin R 0)
    (hv : |v| ≤ margin R 1) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    Inside R u v t ∨ Inside R u v (t - 1 / 2) :=
  sharp_chord_hits hr hu hv ht ht' (by linarith only [sharp_bounds.1])

/-- When one endpoint of each vertical segment of length `H` straddling zero
lies in the tile, connectedness gives a segment with both endpoints in it. -/
theorem chord_interval_of_hits {R : Mat} {u v H : ℝ} (hH : 0 ≤ H) (h0 : Inside R u v 0)
    (hits : ∀ t : ℝ, 0 ≤ t → t ≤ H → Inside R u v t ∨ Inside R u v (t - H)) :
    ∃ a : ℝ, 0 ∈ Set.Icc a (a + H) ∧ ∀ z ∈ Set.Icc a (a + H), Inside R u v z := by
  let S := {t : ℝ | Inside R u v t}
  let T := {t : ℝ | Inside R u v (t - H)}
  have hs : IsClosed S := by
    have he : S = ⋂ j, {t : ℝ | |R 0 j * u + R 1 j * v + R 2 j * t| ≤ 1 / 2} := by
      ext
      simp [S, Inside]
    rw [he]
    exact isClosed_iInter fun j =>
      isClosed_le (f := fun t : ℝ => |R 0 j * u + R 1 j * v + R 2 j * t|) (by fun_prop)
        continuous_const
  have ht : IsClosed T := hs.preimage (f := fun t : ℝ => t - H) (by fun_prop)
  have cover : Set.Icc 0 H ⊆ S ∪ T := fun _ h => hits _ h.1 h.2
  obtain ⟨t, h, hp, hm⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc S T hs ht cover
    ⟨0, ⟨le_rfl, hH⟩, h0⟩
    ⟨H, ⟨hH, le_rfl⟩, by simpa only [T, Set.mem_ofPred_eq, sub_self] using h0⟩
  refine ⟨t - H, ⟨sub_nonpos.mpr h.2, by simpa using h.1⟩, ?_⟩
  intro z hz j
  have h₁ := abs_le.mp (hm j)
  have h₂ := abs_le.mp (hp j)
  have hlo := hz.1
  have hhi : z ≤ t := by simpa using hz.2
  rw [abs_le]
  rcases le_total 0 (R 2 j) with h | h
  · have lo := mul_le_mul_of_nonneg_left hlo h
    have hi := mul_le_mul_of_nonneg_left hhi h
    constructor <;> linarith only [lo, hi, h₁.1, h₂.2]
  · have lo := mul_le_mul_of_nonpos_left hlo h
    have hi := mul_le_mul_of_nonpos_left hhi h
    constructor <;> linarith only [lo, hi, h₁.2, h₂.1]

/-- A vertical half-unit segment through the inner box. -/
theorem half_unit_chord {R : Mat} (hr : IsFrame R) {u v : ℝ}
    (hu : |u| ≤ margin R 0) (hv : |v| ≤ margin R 1) :
    ∃ a : ℝ, ∀ z ∈ Set.Icc a (a + 1 / 2), Inside R u v z := by
  have h0 : Inside R u v 0 := inside_inner hr hu hv (by simpa using hr.margin_nonneg 2)
  obtain ⟨a, _, h⟩ := chord_interval_of_hits (H := 1 / 2) (by norm_num) h0
    (fun _ => chord_hits hr hu hv)
  exact ⟨a, h⟩

end SquarePacking.CubePacking.TwentyTwo
