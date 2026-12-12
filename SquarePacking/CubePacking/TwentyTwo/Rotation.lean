module

public import SquarePacking.CubePacking.TwentyTwo.Frame

/-! # Reducing two inequalities on orthogonal frames to frames with a zero entry -/

@[expose] public section
noncomputable section

open Matrix Finset Set
namespace SquarePacking.CubePacking.TwentyTwo

def linearScore (R : Mat) (w : Axis → ℝ) : ℝ :=
  ∑ i, w i * (|R i 0| + |R i 1|)

def score (R : Mat) (w : Axis → ℝ) (b : ℝ) : ℝ :=
  linearScore R w - b * |R 2 0| * |R 2 1|

private def rotate (R : Mat) (c s : ℝ) : Mat := fun i =>
  ![c * R i 0 + s * R i 1, c * R i 1 - s * R i 0, R i 2]

private theorem rotate_frame {R : Mat} (h : IsFrame R) {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) :
    IsFrame (rotate R c s) := by
  apply frame_of_rows
  intro i k
  rw [← h.rows i k]
  simp [rotate, Fin.sum_univ_three]
  linear_combination (R i 0 * R k 0 + R i 1 * R k 1) * hu

private def signOf (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1

private theorem signOf_mul (u : ℝ) : signOf u * u = |u| := by
  by_cases hu : 0 ≤ u
  · simp [signOf, hu, abs_of_nonneg hu]
  · simp [signOf, hu, abs_of_neg (lt_of_not_ge hu)]

private theorem abs_perturb {c u v : ℝ} (hv : |v| ≤ c * |u|) :
    |c * u + v| = c * |u| + signOf u * v := by
  have hh := abs_le.mp hv
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu] at *
    rw [abs_of_nonneg (by linarith only [hh.1] : 0 ≤ c * u + v)]
    simp [signOf, hu]
  · have hn := lt_of_not_ge hu
    rw [abs_of_neg hn] at *
    rw [abs_of_nonpos (by linarith only [hh.2] : c * u + v ≤ 0)]
    simp [signOf, hu]; ring

private theorem abs_four {c s u v : ℝ} (hu : |s * v| ≤ c * |u|) (hv : |s * u| ≤ c * |v|) :
    (|c * u + s * v| + |c * v - s * u|) + (|c * u - s * v| + |c * v + s * u|) =
      2 * c * (|u| + |v|) ∧
    |c * u + s * v| * |c * v - s * u| + |c * u - s * v| * |c * v + s * u| =
      2 * (c ^ 2 - s ^ 2) * |u| * |v| := by
  rw [sub_eq_add_neg, sub_eq_add_neg, abs_perturb hu, abs_perturb hv,
    abs_perturb (v := -(s * u)) (by simpa using hv),
    abs_perturb (v := -(s * v)) (by simpa using hu)]
  constructor
  · ring
  · linear_combination -2 * s ^ 2 * (signOf v * v) * signOf_mul u -
      2 * s ^ 2 * |u| * signOf_mul v

private theorem compact_frames (R : Mat) :
    IsCompact {M : Mat | IsFrame M ∧ ∀ i, M i 2 = R i 2} := by
  have hc : IsClosed {M : Mat | IsFrame M ∧ ∀ i, M i 2 = R i 2} := by
    change IsClosed ({M : Mat | IsFrame M} ∩ {M : Mat | ∀ i, M i 2 = R i 2})
    apply IsClosed.inter
    · exact isClosed_eq (f := fun M : Mat => M * Mᵀ) (by fun_prop) continuous_const
    · rw [show {M : Mat | ∀ i, M i 2 = R i 2} = ⋂ i : Axis, {M : Mat | M i 2 = R i 2} by ext; simp]
      exact isClosed_iInter fun i =>
        isClosed_eq (f := fun M : Mat => M i 2) (by fun_prop) continuous_const
  apply (isCompact_Icc (a := fun _ _ : Axis => (-1 : ℝ))
    (b := fun _ _ : Axis => (1 : ℝ))).of_isClosed_subset hc
  intro M h
  exact ⟨fun i j => (abs_le.mp (h.1.entry_le i j)).1, fun i j => (abs_le.mp (h.1.entry_le i j)).2⟩

/-- Minimize with the third column fixed. Small opposite rotations of the first two
columns contradict minimality at a frame with six nonzero entries. -/
theorem reduce_to_zero_of_min (R : Mat) (hr : IsFrame R) (w : Axis → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hgap : ∀ M : Mat, IsFrame M → (∀ i, M i 2 = R i 2) →
      score M w b ≤ score R w b → (∀ i, M i 0 ≠ 0 ∧ M i 1 ≠ 0) →
      4 * b * |M 2 0| * |M 2 1| < linearScore M w) :
    ∃ M : Mat, IsFrame M ∧ (∀ i, M i 2 = R i 2) ∧ score M w b ≤ score R w b ∧
      ∃ i, M i 0 = 0 ∨ M i 1 = 0 := by
  classical
  let S := {M : Mat | IsFrame M ∧ ∀ i, M i 2 = R i 2}
  have hrS : R ∈ S := ⟨hr, fun _ => rfl⟩
  have hc : Continuous (fun M : Mat => score M w b) := by unfold score linearScore; fun_prop
  obtain ⟨M, hm, hmin⟩ := (compact_frames R).exists_isMinOn ⟨R, hrS⟩ hc.continuousOn
  refine ⟨M, hm.1, hm.2, hmin hrS, ?_⟩
  by_contra! hn
  have hg := hgap M hm.1 hm.2 (hmin hrS) hn
  let f := fun i : Axis => min |M i 0| |M i 1|
  let m := Finset.univ.inf' Finset.univ_nonempty f
  have hmpos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ =>
    lt_min (abs_pos.mpr (hn i).1) (abs_pos.mpr (hn i).2)
  have hmle (i : Axis) : m ≤ |M i 0| ∧ m ≤ |M i 1| :=
    le_min_iff.mp (Finset.inf'_le f (Finset.mem_univ i))
  let s := m / 4
  let c := Real.sqrt (1 - s ^ 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsle : s ≤ 1 / 4 := by dsimp [s]; linarith only [(hmle 0).1, hm.1.entry_le 0 0]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hsle)])
    dsimp [c]; linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcl : 1 / 2 ≤ c := by
    by_contra! hlt
    nlinarith [mul_self_le_mul_self hc0 hlt.le, mul_self_le_mul_self hs.le hsle]
  have hcu : c < 1 := by
    by_contra! hge
    nlinarith [mul_self_le_mul_self zero_le_one hge, sq_pos_of_pos hs]
  have hpert (i j k : Axis) (hj : m ≤ |M i j|) : |s * M i k| ≤ c * |M i j| := by
    rw [abs_mul, abs_of_pos hs]
    calc
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left (hm.1.entry_le i k) hs.le
      _ ≤ c * |M i j| := by
        have h1 := mul_le_mul_of_nonneg_right hcl (abs_nonneg (M i j))
        dsimp [s]; linarith
  have he (i : Axis) := abs_four (hpert i 0 1 (hmle i).1) (hpert i 1 0 (hmle i).2)
  let P := rotate M c s
  let N := rotate M c (-s)
  have hp : P ∈ S := ⟨rotate_frame hm.1 hcs, hm.2⟩
  have hn' : N ∈ S := ⟨rotate_frame hm.1 (by simpa using hcs), hm.2⟩
  have hlin : linearScore P w + linearScore N w = 2 * c * linearScore M w := by
    simp only [linearScore, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w i * _ + w i * _ = _
    have ha := (he i).1
    simp [P, N, rotate, sub_eq_add_neg] at ha ⊢
    linear_combination w i * ha
  have hprod : |P 2 0| * |P 2 1| + |N 2 0| * |N 2 1| =
      2 * (c ^ 2 - s ^ 2) * |M 2 0| * |M 2 1| := by
    simpa [P, N, rotate, sub_eq_add_neg] using (he 2).2
  have hpmin := hmin hp
  have hnmin := hmin hn'
  change linearScore M w - _ ≤ linearScore P w - _ at hpmin
  change linearScore M w - _ ≤ linearScore N w - _ at hnmin
  have hh : 2 * (1 + c) * b * |M 2 0| * |M 2 1| < linearScore M w :=
    by
      have hprod0 : 0 ≤ b * |M 2 0| * |M 2 1| := by positivity
      nlinarith only [hg, mul_nonneg (sub_nonneg.mpr hcu.le) hprod0]
  have hstrict := mul_pos (sub_pos.mpr hcu) (sub_pos.mpr hh)
  nlinarith only [hstrict, hpmin, hnmin, hlin,
    congrArg (fun z : ℝ => b * z) hprod, congrArg (fun z : ℝ => b * |M 2 0| * |M 2 1| * z) hcs]

theorem reduce_to_zero (R : Mat) (hr : IsFrame R) (w : Axis → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hgap : ∀ M : Mat, IsFrame M → (∀ i, M i 2 = R i 2) →
      (∀ i, M i 0 ≠ 0 ∧ M i 1 ≠ 0) → 4 * b * |M 2 0| * |M 2 1| < linearScore M w) :
    ∃ M : Mat, IsFrame M ∧ (∀ i, M i 2 = R i 2) ∧ score M w b ≤ score R w b ∧
      ∃ i, M i 0 = 0 ∨ M i 1 = 0 :=
  reduce_to_zero_of_min R hr w hb (fun M hm he _ => hgap M hm he)

end SquarePacking.CubePacking.TwentyTwo
