module

public import SquarePacking.WastedSpace.Slicing.Average
public import SquarePacking.Finite.SevenDeletions.Projection
public import SquarePacking.Finite.TileBounds
import Mathlib.Tactic.FinCases

/-! # Local geometry for the six directions

Use open squares and four open exterior half-planes, labelled respectively
by the sine of the inclination and zero. Each pair that can violate the
direct estimate gets a single cut on every line and two centre probes
on the lines witnessing its label difference.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

open SquarePacking.Finite.SevenDeletions

abbrev Body := UnitSquare ⊕ Fin 4

def region (L : ℝ) : Body → Set Point
  | .inl q => q.openTile
  | .inr j => ![{p | p.1 < 0}, {p | L < p.1}, {p | p.2 < 0}, {p | L < p.2}] j

def value : Body → ℝ
  | .inl q => sin q.inclination
  | .inr _ => 0

/-- An algebraic description of the folded label for the real checks. -/
def folded (q : UnitSquare) : Prop :=
  let u := sin q.inclination
  0 ≤ u ∧ u ^ 2 ≤ 1 / 2 ∧
    u ^ 2 * (1 - u ^ 2) = (sin q.angle) ^ 2 * (cos q.angle) ^ 2

theorem fold (q : UnitSquare) : folded q := by
  have four (x : ℝ) : cos (4 * x) = 1 - 8 * sin x ^ 2 * cos x ^ 2 := by
    rw [show 4 * x = 2 * (2 * x) by ring,cos_two_mul']
    have h := sin_sq_add_cos_sq (2 * x)
    rw [sin_two_mul] at h ⊢
    linarith only [h]
  have eq : cos (4 * q.inclination) = cos (4 * q.angle) := by
    rw [UnitSquare.inclination,mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      cos_abs,Real.Angle.cos_toReal]
    rfl
  rw [four,four] at eq
  have a := q.inclination_nonneg
  have b := q.inclination_le
  have u := sin_nonneg_of_nonneg_of_le_pi a (by linarith [pi_pos])
  have z := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] :
    -(π / 2) ≤ q.inclination) (by linarith [pi_pos]) b
  rw [sin_pi_div_four] at z
  refine ⟨u,?_,?_⟩
  · nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [show 1 - sin q.inclination ^ 2 = cos q.inclination ^ 2 by
      linarith [sin_sq_add_cos_sq q.inclination]]
    linarith

theorem directions (i : Fin 3) :
    (cos (axes i).angle, -sin (axes i).angle) =
    ![(1,0), (√3 / 2, 1 / 2), (1 / 2, √3 / 2)] i := by
  fin_cases i <;> norm_num [axes,show 2 * (π / 6) = π / 3 by ring,
    sin_pi_div_six,cos_pi_div_six,sin_pi_div_three,cos_pi_div_three]

def valid (L : ℝ) : Body → Prop
  | .inl q => folded q ∧ q.closedTile ⊆ rect L L ∧
    q.center.1 ∈ Icc (1 / 2) (L - 1 / 2) ∧ q.center.2 ∈ Icc (1 / 2) (L - 1 / 2)
  | .inr _ => True

def different : Body → Body → Prop
  | .inl q, .inl r =>
    1 ≤ (q.center.1 - r.center.1) ^ 2 + (q.center.2 - r.center.2) ^ 2 ∧
    ∃ n, (Projection.Axis n ∨ n.1 ≠ 0 ∧ n.2 ≠ 0) ∧
      (Projection.upper q n ≤ Projection.lower r n ∨ Projection.upper r n ≤ Projection.lower q n)
  | .inr i, .inr j => i ≠ j
  | _, _ => True

def jump (i j : Body) := |value i - value j|

def interaction (L : ℝ) (i j : Body) : Prop :=
  ∃ a x w y, world a (x, y) ∈ region L i ∧ world a (w, y) ∈ region L j ∧
    16 * |x - w| < jump i j

/-- The first component of the inverse of world a, or an exterior sample
when the direction is perpendicular to the wall. -/
def stamp (L : ℝ) (a : Dir) : Body → ℝ
  | .inl q =>
    let p := (axes a.1).verticalLine q.center.1 q.center.2
    if a.2 then p.2 else p.1
  | .inr j => if j.val % 2 = 0 then -1 else L + 1

def kept (a : Dir) (y : ℝ) : Body → Prop
  | .inl q =>
    let p := (axes a.1).verticalLine q.center.1 q.center.2
    |y - (if a.2 then p.1 else p.2)| ≤ 34 / 100
  | .inr j => a.1 = 0 ∧ (a.2 = true ↔ 2 ≤ j.val)

/-- A separating line c*x + s*y = b, a triangular correction and two
band endpoints. Reversed endpoints represent an empty band. -/
structure Witness where
  c : ℝ
  s : ℝ
  b : ℝ
  z : ℝ
  r : ℝ
  pos : 0 < r
  left : ℝ
  right : ℝ

def Witness.cut (w : Witness) (y : ℝ) := (w.b - w.s * y) / w.c

def Witness.trace (w : Witness) (L : ℝ) (i j : Body) (a : Dir) : Trace where
  z := w.z
  r := w.r
  pos := w.pos
  cut := w.cut
  band := Icc w.left w.right
  low := min (stamp L a i) (stamp L a j)
  high := max (stamp L a i) (stamp L a j)
  measurable := measurableSet_Icc
  finite := measure_Icc_lt_top.ne

/-- The external inequalities involve just six tuples of real parameters.
Lean computes the band lengths when assembling the estimates. -/
structure LocalBounds (L : ℝ) (i j : Body) (W : Dir → Witness) : Prop where
  width : 3 / 5 ≤ ∑ a, max ((W a).right - (W a).left) 0
  area : ∑ a, (W a).r ≤ 17 / 64
  crossing : ∀ a x w y, world a (x, y) ∈ region L i → world a (w, y) ∈ region L j →
    16 * |x - w| < jump i j →
    min x w < (W a).cut y ∧ (W a).cut y ≤ max x w ∧
    jump i j ≤ peak (jump i j) (W a).z (W a).r y + 16 * |x - w|
  probe : ∀ a y, (W a).left ≤ y → y ≤ (W a).right →
    kept a y i ∧ kept a y j ∧
    world a (stamp L a i, y) ∈ region L i ∧ world a (stamp L a j, y) ∈ region L j

/-- Fixed-size algebraic inputs of the directional check. -/
structure Checks : Prop where
  pair : ∀ {L i j}, 0 ≤ L → valid L i → valid L j → different i j →
    interaction L i j → ∃ W, LocalBounds L i j W
  third : ∀ {L i j k}, 0 ≤ L → valid L i → valid L j → valid L k →
    different i j → different i k → different j k → interaction L i j →
    ∀ a y, kept a y i → kept a y j → kept a y k →
    stamp L a k ∉ Icc (min (stamp L a i) (stamp L a j)) (max (stamp L a i) (stamp L a j))

abbrev Idx (n : ℕ) := Fin n ⊕ Fin 4

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

def body : Idx n → Body := Sum.map P.tile id
def zones (i : Idx n) := region L (body P i)
def signs (i : Idx n) := value (body P i)

theorem valid_body (i) : valid L (body P i) := by
  cases i with
  | inl i => exact ⟨fold _, P.contained i, Finite.center_range (P.contained i)⟩
  | inr i => exact True.intro

theorem distinct {i j} (h : i ≠ j) : different (body P i) (body P j) := by
  rcases i with i|i <;> rcases j with j|j
  · have hd := P.disjoint (show i ≠ j from fun e => h (by rw [e]))
    exact ⟨Finite.center_separation hd, Projection.separate hd⟩
  · exact True.intro
  · exact True.intro
  · exact fun e => h (congrArg Sum.inr e)

theorem zones_measurable (i) : MeasurableSet (zones P i) := by
  rcases i with i|i
  · exact (P.tile i).isOpen_openTile.measurableSet
  fin_cases i
  · exact measurableSet_lt measurable_fst measurable_const
  · exact measurableSet_lt measurable_const measurable_fst
  · exact measurableSet_lt measurable_snd measurable_const
  · exact measurableSet_lt measurable_const measurable_snd

private theorem outside_rect {p : Point} (h : p ∉ rect L L) :
    ∃ i, p ∈ zones P i ∧ signs P i = 0 := by
  by_cases a : p.1 < 0
  · exact ⟨.inr 0, a, rfl⟩
  by_cases b : L < p.1
  · exact ⟨.inr 1, b, rfl⟩
  by_cases c : p.2 < 0
  · exact ⟨.inr 2, c, rfl⟩
  exact ⟨.inr 3, show L < p.2 from lt_of_not_ge fun d =>
    h ⟨⟨not_lt.mp a, not_lt.mp b⟩, not_lt.mp c, d⟩, rfl⟩

theorem exterior (a : Dir) (y x : ℝ) :
    ∃ i j u w, u ∈ slice (zones P) a y i ∧ w ∈ slice (zones P) a y j ∧
      u ≤ x ∧ x ≤ w ∧ signs P i = 0 ∧ signs P j = 0 := by
  let D := 2 * |L| + |x| + 1
  have out (t : ℝ) (ht : |t| = D) : world a (t, y) ∉ rect L L := by
    rintro ⟨⟨p, q⟩, r, s⟩
    have h := world_sq a (t, y)
    simp only at h
    have big : 2 * L < |t| := by rw [ht]; unfold D; linarith [le_abs_self L, abs_nonneg x]
    nlinarith [sq_nonneg y, sq_lt_sq₀ (by linarith : 0 ≤ 2 * L) (abs_nonneg t) |>.mpr big,
      sq_abs t]
  have pos : 0 ≤ D := by unfold D; positivity
  obtain ⟨i, hi, ei⟩ := outside_rect P (out (-D) (by rw [abs_neg, abs_of_nonneg pos]))
  obtain ⟨j, hj, ej⟩ := outside_rect P (out D (abs_of_nonneg pos))
  exact ⟨i, j,-D, D, hi, hj, by unfold D; linarith [neg_le_abs x, abs_nonneg L],
    by unfold D; linarith [le_abs_self x, abs_nonneg L], ei, ej⟩

theorem gaps : (⋃ i, zones P i)ᶜ = rect L L \ ⋃ i, (P.tile i).openTile := by
  ext p
  constructor
  · intro h
    have b : p ∈ rect L L := by
      by_contra e
      obtain ⟨i, hi,_⟩ := outside_rect P e
      exact h (mem_iUnion.mpr ⟨i, hi⟩)
    refine ⟨b, fun e => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp e
    exact h (mem_iUnion.mpr ⟨.inl i, hi⟩)
  · rintro ⟨b, e⟩ h
    obtain ⟨i|j, hi⟩ := mem_iUnion.mp h
    · exact e (mem_iUnion.mpr ⟨i, hi⟩)
    obtain ⟨⟨l, r⟩, s, t⟩ := b
    fin_cases j <;> simp [zones, body, region] at hi <;> linarith

theorem waste (hl : 0 ≤ L) : volume.real (⋃ i, zones P i)ᶜ = P.waste := by
  have h : volume (⋃ i, (P.tile i).openTile) = Fintype.card (Fin n) := by
    rw [measure_iUnion P.disjoint (fun i => (P.tile i).isOpen_openTile.measurableSet)]
    simp [tsum_fintype]
  rw [gaps, measureReal_def, measure_sdiff (iUnion_subset fun i =>
    (P.tile i).openTile_subset_closedTile.trans (P.contained i))
    (MeasurableSet.iUnion fun i => (P.tile i).isOpen_openTile.measurableSet).nullMeasurableSet
    (by simp [h]), h]
  have eq := P.volume_uncovered hl
  rw [Packing.uncovered,measure_sdiff (iUnion_subset P.contained)
    (MeasurableSet.iUnion fun i => (P.tile i).isClosed_closedTile.measurableSet).nullMeasurableSet
    (by simp [P.volume_covered]), P.volume_covered] at eq
  rw [eq, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)]

end SquarePacking.WastedSpace.Slicing
