module

public import SquarePacking.CubePacking.UniformCaps
public import SquarePacking.CubePacking.WallSections
public import SquarePacking.CubePacking.SixFaceTransfer
public import SquarePacking.CubePacking.SquareDirections

/-! # Rational cap and section bounds for an orientation box -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking.SixFace

/-- The two local estimates use the same extraction height and different cap depths. -/
inductive Cut where
  | halfStrip | onePlane
  deriving DecidableEq

namespace Cut

def depth : Cut → ℚ
  | .halfStrip => 1 / 2
  | .onePlane => 17 / 20

def areaWeight : Cut → ℚ
  | .halfStrip => 3 / 31
  | .onePlane => 27 / 70

def automaticHeight : Cut → ℚ
  | .halfStrip => 1 / 2
  | .onePlane => 13 / 28

end Cut

/-- Rational lower and upper bounds for the three nonnegative direction cosines. -/
structure Bounds where
  aLo : ℚ
  aHi : ℚ
  bLo : ℚ
  bHi : ℚ
  cLo : ℚ
  cHi : ℚ

namespace Bounds

def encloses (B : Bounds) (q : UnitCube) : Prop :=
  0 < B.aLo ∧ 0 ≤ B.bLo ∧ 0 ≤ B.cLo ∧
  (B.aLo : ℝ) ≤ q.verticalRow 0 ∧ q.verticalRow 0 ≤ (B.aHi : ℝ) ∧
  (B.bLo : ℝ) ≤ q.verticalRow 1 ∧ q.verticalRow 1 ≤ (B.bHi : ℝ) ∧
  (B.cLo : ℝ) ≤ q.verticalRow 2 ∧ q.verticalRow 2 ≤ (B.cHi : ℝ)

def capUpper (B : Bounds) (u : ℚ) : ℚ := UniformCap.formula [B.aLo, B.bLo, B.cLo] 0 u

def areaLower (B : Bounds) (u : ℚ) : ℚ := max 0 ((1 -
  UniformCap.formula [B.bLo, B.cLo] 0 (B.bHi + B.cHi - u) -
  UniformCap.formula [B.bLo, B.cLo] 0 (u - B.aLo)) / B.aHi)

private theorem cap_upper (B : Bounds) {q : UnitCube} (h : B.encloses q) {z : ℝ} {u : ℚ}
    (hu : z - q.center 2 + (∑ j, q.verticalRow j) / 2 = (u : ℝ)) :
    volume.real (q.lowerCap z) ≤ (B.capUpper u : ℝ) := by
  obtain ⟨hA, hB, hC, ha, _, hb, _, hc, _⟩ := h
  let a : Point3 := ![(B.aLo : ℝ), (B.bLo : ℝ), (B.cLo : ℝ)]
  have hlo : 0 ≤ a := by
    intro j; fin_cases j
    exacts [Rat.cast_nonneg.mpr hA.le, Rat.cast_nonneg.mpr hB, Rat.cast_nonneg.mpr hC]
  have hrow : a ≤ q.verticalRow := by intro j; fin_cases j; exacts [ha, hb, hc]
  rw [UniformCap.lowerCap_eq_mass, hu]
  refine (UniformCap.mass_mono hrow (le_refl (u : ℝ))).trans_eq ?_
  rw [UniformCap.mass_eq_formula a hlo, capUpper, UniformCap.cast_formula]
  simp [a, List.ofFn_succ]

private theorem tail_upper {b c z : ℝ} {l m v : ℚ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hb : (l : ℝ) ≤ b) (hc : (m : ℝ) ≤ c) (ht : z ≤ (v : ℝ)) :
    uniformTail b c z ≤ (UniformCap.formula [l, m] 0 v : ℝ) := by
  let lo : Fin 2 → ℝ := ![(l : ℝ), (m : ℝ)]
  have hlo : 0 ≤ lo := by
    intro i; fin_cases i; exacts [Rat.cast_nonneg.mpr hl, Rat.cast_nonneg.mpr hm]
  have hrow : lo ≤ ![b, c] := by intro i; fin_cases i; exacts [hb, hc]
  rw [UniformCap.tail_eq_mass]
  refine (UniformCap.mass_mono hrow ht).trans_eq ?_
  rw [UniformCap.mass_eq_formula lo hlo]
  simp [lo, List.ofFn_succ]

private theorem area_lower (B : Bounds) {q : UnitCube} (h : B.encloses q) {z : ℝ} {u : ℚ}
    (hu : z - q.center 2 + (∑ j, q.verticalRow j) / 2 = (u : ℝ)) :
    (B.areaLower u : ℝ) ≤ volume.real (q.sectionAt z) := by
  obtain ⟨hA, hB, hC, ha, ha', hb, hb', hc, hc'⟩ := h
  have hpos : 0 < q.verticalRow 0 := lt_of_lt_of_le (by exact_mod_cast hA) ha
  have hhi := hpos.trans_le ha'
  have area := q.section_area_eq z hpos
  rw [hu, ← div_eq_inv_mul, eq_div_iff hpos.ne'] at area
  have cover := one_le_band_add_tails (q.verticalRow 0) (q.verticalRow 1) (q.verticalRow 2) (u : ℝ)
  rw [← area] at cover
  have tail₁ := tail_upper hB hC hb hc (v := u - B.aLo)
    (show (u : ℝ) - q.verticalRow 0 ≤ ((u - B.aLo : ℚ) : ℝ) by push_cast; linarith)
  have tail₂ := tail_upper hB hC hb hc (v := B.bHi + B.cHi - u)
    (show q.verticalRow 1 + q.verticalRow 2 - u ≤ ((B.bHi + B.cHi - u : ℚ) : ℝ) by
      push_cast; linarith)
  rw [areaLower, Rat.cast_max, Rat.cast_zero]
  refine max_le measureReal_nonneg ?_
  push_cast
  apply (div_le_iff₀ hhi).mpr
  push_cast [UniformCap.cast_formula] at tail₁ tail₂ ⊢
  simp only [List.map_cons, List.map_nil] at tail₁ tail₂ ⊢
  linarith only [cover, tail₁, tail₂, mul_le_mul_of_nonneg_left ha'
    (measureReal_nonneg (μ := volume) (s := q.sectionAt z))]

/-- An arithmetic test of the bad branch at the stated bottom height. -/
def capTest (B : Bounds) (mode : Cut) (m : ℚ) : Bool :=
  decide (B.capUpper (mode.depth - m) ≤ mode.areaWeight * B.areaLower (17 / 20 - m))

/-- A successful cap test at one height controls every later bottom height. -/
theorem capTest_sound (B : Bounds) {q : UnitCube} (H : B.encloses q) (mode : Cut) (m : ℚ)
    (hm : (m : ℝ) ≤ q.center 2 - (∑ j, q.verticalRow j) / 2)
    (ht : B.capTest mode m = true) :
    volume.real (q.lowerCap mode.depth) ≤
      (mode.areaWeight : ℝ) * volume.real (q.sectionAt (17 / 20)) := by
  let d := q.center 2 - (∑ j, q.verticalRow j) / 2 - m
  let r : ℝ := 17 / 20
  let δ := r - (mode.depth : ℝ)
  have hδ : 0 ≤ δ := by cases mode <;> norm_num [δ, r, Cut.depth]
  have hC : 0 ≤ (mode.areaWeight : ℝ) := by cases mode <;> norm_num [Cut.areaWeight]
  have cap := B.cap_upper H (z := r + d - δ) (u := mode.depth - m)
    (by dsimp [d, δ]; push_cast; ring)
  have area := B.area_lower H (z := r + d) (u := 17 / 20 - m) (by dsimp [d, r]; push_cast; ring)
  have rat := of_decide_eq_true ht
  have score : (B.capUpper (mode.depth - m) : ℝ) ≤
      (mode.areaWeight : ℝ) * (B.areaLower (17 / 20 - m) : ℝ) := by exact_mod_cast rat
  have bound := q.lowerCap_bound_of_test (s := r) (t := r + d) (by dsimp [d]; linarith)
    hδ hC (cap.trans (score.trans (mul_le_mul_of_nonneg_left area hC)))
  simpa only [δ, sub_sub_cancel] using bound

end Bounds

/-- The shifted cap test becomes automatic when the lowest point of the cube
is far enough from the wall. -/
private theorem automatic (mode : Cut) (q : UnitCube) (hn : ∀ j, 0 ≤ q.verticalRow j)
    (h : (mode.automaticHeight : ℝ) ≤ q.center 2 - (∑ j, q.verticalRow j) / 2) :
    volume.real (q.lowerCap mode.depth) ≤
      (mode.areaWeight : ℝ) * volume.real (q.sectionAt (17 / 20)) := by
  let m := q.center 2 - (∑ j, q.verticalRow j) / 2
  have floor (p : Point3) (hp : p ∈ q.closedTile) : m ≤ p 2 := by
    have height := q.height_displacement (q.coord p)
    change q.frame.symm (q.frame (p - q.center)) 2 = _ at height
    rw [q.frame.symm_apply_apply] at height
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (abs_le.mp (q.mem_closedTile.mp hp j)).1 (hn j))
    simp only [← Finset.sum_mul] at lower
    change p 2 - q.center 2 = _ at height
    dsimp [m]; linarith only [lower, height]
  cases mode with
  | halfStrip =>
    have hm : 1 / 2 ≤ m := by simpa [Cut.automaticHeight, m] using h
    have he : q.lowerCap (1 / 2) = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun p hp => (show p 2 < 1 / 2 from hp.2).not_ge (hm.trans (floor p hp.1)))
    norm_num [Cut.depth, Cut.areaWeight, he, measureReal_nonneg]
  | onePlane =>
    have hsum : 1 ≤ ∑ j, q.verticalRow j := by
      have hs := q.sum_sq_verticalRow
      rw [Fin.sum_univ_three] at hs ⊢
      nlinarith only [hs, hn 0, hn 1, hn 2, mul_nonneg (hn 0) (hn 1),
        mul_nonneg (hn 1) (hn 2), mul_nonneg (hn 0) (hn 2),
        sq_nonneg (q.verticalRow 0 + q.verticalRow 1 + q.verticalRow 2 - 1)]
    have hm : 13 / 28 ≤ m := by simpa [Cut.automaticHeight, m] using h
    have hc : 17 / 20 ≤ q.center 2 := by dsimp [m] at hm; linarith
    have bound := q.lowerCap_le_depth_mul_section floor hc
    have hwidth : max (17 / 20 - m) 0 ≤ 27 / 70 := max_le (by linarith) (by norm_num)
    simpa [Cut.depth, Cut.areaWeight] using
      bound.trans (mul_le_mul_of_nonneg_right hwidth measureReal_nonneg)

namespace Bounds

def score (B : Bounds) (mode : Cut) (m : ℚ) : Bool :=
  decide (mode.automaticHeight ≤ m) || B.capTest mode m

theorem score_sound (B : Bounds) {q : UnitCube} (H : B.encloses q) (mode : Cut) {m : ℚ}
    (hm : (m : ℝ) ≤ q.center 2 - (∑ j, q.verticalRow j) / 2) (ht : B.score mode m = true) :
    volume.real (q.lowerCap mode.depth) ≤
      (mode.areaWeight : ℝ) * volume.real (q.sectionAt (17 / 20)) := by
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · have h' : mode.automaticHeight ≤ m := of_decide_eq_true h
    obtain ⟨hA, hB, hC, ha, _, hb, _, hc, _⟩ := H
    apply automatic mode q _ ((Rat.cast_le.mpr h').trans hm)
    intro j
    fin_cases j
    exacts [(Rat.cast_nonneg.mpr hA.le).trans ha, (Rat.cast_nonneg.mpr hB).trans hb,
      (Rat.cast_nonneg.mpr hC).trans hc]
  · exact B.capTest_sound H mode m hm h

def withCapacity (B : Bounds) (mode : Cut) (K : ℚ) : Bool :=
  decide (max 0 (2 * (17 / 20) - (B.aLo + B.bLo + B.cLo)) ≤ K) &&
    B.score mode (max 0 (17 / 20 - (B.aHi + B.bHi + B.cHi) / 2 + K / 2))

/-- A certified capacity handles early heights. Failure to extract a square
forces the bottom height past the point at which the cap test was run. -/
theorem withCapacity_sound (B : Bounds) {q : UnitCube} (H : B.encloses q)
    (hw : ∀ p ∈ q.closedTile, 0 ≤ p 2) (mode : Cut) {K : ℚ}
    (hs : Supports q.verticalRow (K : ℝ)) (ht : B.withCapacity mode K = true) :
    q.containsSquareAt (17 / 20) ∨ volume.real (q.lowerCap mode.depth) ≤
      (mode.areaWeight : ℝ) * volume.real (q.sectionAt (17 / 20)) := by
  obtain ⟨hK, test⟩ := Bool.and_eq_true_iff.mp ht
  have hK' := of_decide_eq_true hK
  by_cases good : 2 * |17 / 20 - q.center 2| ≤ (K : ℝ)
  · apply Or.inl (hs.inscribe q rfl _ good)
    obtain ⟨hA, hB, hC, ha, _, hb, _, hc, _⟩ := H
    intro j; fin_cases j
    exacts [(Rat.cast_nonneg.mpr hA.le).trans ha, (Rat.cast_nonneg.mpr hB).trans hb,
      (Rat.cast_nonneg.mpr hC).trans hc]
  · apply Or.inr (B.score_sound H mode _ test)
    obtain ⟨_, _, _, ha, ha', hb, hb', hc, hc'⟩ := H
    have hf := q.height_above_floor hw
    rw [Fin.sum_univ_three] at hf ⊢
    push_cast at *
    have hbound : (2 * (17 / 20) - (B.aLo + B.bLo + B.cLo) : ℚ) ≤ K :=
      (le_max_right _ _).trans hK'
    have hlo := (Rat.cast_le (K := ℝ)).mpr hbound
    push_cast at hlo
    apply max_le (by linarith)
    by_contra! hn
    apply good
    rw [show 2 * |17 / 20 - q.center 2| = |2 * (17 / 20 - q.center 2)| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)], abs_le]
    constructor <;> linarith

end Bounds

/-- A wall section either contains a unit square or its area pays for the cap. -/
def Alternative (mode : Cut) (q : UnitCube) : Prop :=
  q.containsSquareAt (17 / 20) ∨ volume.real (q.lowerCap mode.depth) ≤
    (mode.areaWeight : ℝ) * volume.real (q.sectionAt (17 / 20))

theorem Alternative.nearAxis {q : UnitCube} {a b c : ℝ} (row : q.verticalRow = ![a, b, c])
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (ha : 97 / 100 ≤ a) (hw : ∀ p ∈ q.closedTile, 0 ≤ p 2) (mode : Cut) : Alternative mode q := by
  have hn (j : Fin 3) : 0 ≤ (![a, b, c] : Point3) j := by
    fin_cases j; exacts [hc.trans (hcb.trans hba), hc.trans hcb, hc]
  have hf := q.height_above_floor hw
  have sum : (∑ j, q.verticalRow j) = a + b + c := by rw [row, Fin.sum_univ_three]; rfl
  rw [sum] at hf
  by_cases late : (mode.automaticHeight : ℝ) ≤ q.center 2 - (∑ j, q.verticalRow j) / 2
  · exact Or.inr (automatic mode q (row ▸ hn) late)
  have hauto : (mode.automaticHeight : ℝ) ≤ 1 / 2 := by
    cases mode <;> norm_num [Cut.automaticHeight]
  rw [sum] at late
  obtain ⟨frame, _, _⟩ := supports_of_flat_nonneg hc hcb hba unit (by linarith)
  have width : b + c ≤ 7 / 20 := by
    have ha₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 97 / 100) ha 2
    apply (sq_le_sq₀ (add_nonneg (hc.trans hcb) hc) (by norm_num)).mp
    nlinarith only [ha₂, unit, sq_nonneg (b - c)]
  apply Or.inl (frame.inscribe q row hn _)
  rw [show 2 * |17 / 20 - q.center 2| = |2 * (17 / 20 - q.center 2)| by
    rw [abs_mul]; norm_num, abs_le]
  constructor <;> linarith

/-- Sorting the intrinsic axes preserves the physical closed tile and every
cap and section used in a wall estimate. -/
theorem wallEstimate_of_alternatives (mode : Cut)
    (H : ∀ q : UnitCube, (∀ i, 0 ≤ q.verticalRow i) → Antitone q.verticalRow →
      (∀ p ∈ q.closedTile, 0 ≤ p 2) → Alternative mode q) :
    WallEstimate mode.depth (17 / 20) ((mode.depth : ℝ) - mode.areaWeight) := by
  intro q hw
  obtain ⟨q', _, htile, hn, hs⟩ := q.exists_sorted
  have alt := H q' hn hs (fun p hp => hw p (htile ▸ hp))
  unfold Alternative UnitCube.containsSquareAt UnitCube.sectionAt UnitCube.lowerCap at alt
  rw [htile] at alt
  change Alternative mode q at alt
  classical
  by_cases good : q.containsSquareAt (17 / 20)
  · simp only [UnitCube.squareIndicator, ite_eq_left good, mul_one, sub_sub_cancel]
    cases mode with
    | halfStrip =>
      have h := q.halfStrip_of_containsSquare hw good
      norm_num [Cut.depth, Cut.areaWeight] at *
      linarith
    | onePlane =>
      norm_num [Cut.depth, Cut.areaWeight]
      linarith only [q.onePlane_of_containsSquare hw good]
  · have bad := alt.resolve_left good
    simpa only [UnitCube.squareIndicator, ite_eq_right good, mul_zero, add_zero,
      sub_sub_cancel] using bad

end SquarePacking.CubePacking.SixFace
