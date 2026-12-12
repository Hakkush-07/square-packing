module

public import SquarePacking.Piercing.Planar.Periodic.Chord
public import SquarePacking.Piercing.Planar.Periodic.Local

/-! # Empty circumdisks on both sides of an edge

With endpoints at (±t/2,0), move the centre of an empty disk along the
perpendicular bisector. Each site gives a linear inequality in the height
of the centre. The two extreme heights are attained by sites on opposite
sides of the edge. They may coincide in the cocircular case.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

variable {P : PeriodicCover 2} {R : Frame} {o : Point 2} {p t e : ℝ}

/-- At heights up to 3/4 only sites within distance two can obstruct the disk. -/
private theorem far {z : Point 2} (hz : 4 < z 0 ^ 2 + z 1 ^ 2)
    (ht : t ^ 2 ≤ 2) (hp : p ^ 2 ≤ (3 / 4 : ℝ) ^ 2) :
    t ^ 2 / 4 + p ^ 2 ≤ z 0 ^ 2 + (z 1 - p) ^ 2 := by
  linarith only [hz, ht, hp, sq_nonneg (z 0), sq_nonneg (z 1 - 2 * p)]

/-- The sign e chooses the upward or downward direction. -/
private def cap (t e : ℝ) (z : Point 2) :=
  (z 0 ^ 2 + z 1 ^ 2 - t ^ 2 / 4) / (2 * (e * z 1))

private theorem cap_iff {z : Point 2} (he : e ^ 2 = 1) (hz : 0 < e * z 1) :
    t ^ 2 / 4 + p ^ 2 ≤ z 0 ^ 2 + (z 1 - p) ^ 2 ↔ e * p ≤ cap t e z := by
  rw [cap, le_div_iff₀ (by positivity)]
  have eq : e * p * (2 * (e * z 1)) = 2 * p * z 1 := by
    rw [show e * p * (2 * (e * z 1)) = 2 * p * z 1 * e ^ 2 by ring, he, mul_one]
  rw [eq]
  constructor <;> intro h <;> linarith only [h]

private theorem behind {a : ℝ} {z : Point 2} (he : e ^ 2 = 1) (hz : e * z 1 ≤ 0)
    (ha : e * p ≤ e * a)
    (h : t ^ 2 / 4 + p ^ 2 ≤ z 0 ^ 2 + (z 1 - p) ^ 2) :
    t ^ 2 / 4 + a ^ 2 ≤ z 0 ^ 2 + (z 1 - a) ^ 2 := by
  have h₁ := mul_le_mul_of_nonpos_right ha hz
  have eq (q : ℝ) : e * q * (e * z 1) = q * z 1 := by
    rw [show e * q * (e * z 1) = q * z 1 * e ^ 2 by ring, he, mul_one]
  rw [eq, eq] at h₁
  linarith only [h, h₁]

private theorem endpoint (hw : Wide P) (h : EmptyCircumdisk (localMarks P R o) t p)
    (he : e ^ 2 = 1) :
    ∃ a, EmptyCircumdisk (localMarks P R o) t a ∧
      (∀ s, EmptyCircumdisk (localMarks P R o) t s → e * s ≤ e * a) ∧
      ∃ z ∈ localMarks P R o, 0 < e * z 1 ∧ onChordCircle t a z := by
  classical
  let S := localMarks P R o
  have ht : t ^ 2 ≤ 2 := by linarith only [radius_bound h, sq_nonneg p]
  have hp : |e * p| ≤ 3 / 4 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, he, one_mul]
    linarith only [radius_bound h, sq_nonneg t]
  let b := e * (3 / 4)
  have eb : e * b = 3 / 4 := by rw [show e * b = e ^ 2 * (3 / 4) by unfold b; ring, he, one_mul]
  have eb' : b ^ 2 = (3 / 4 : ℝ) ^ 2 := by unfold b; rw [mul_pow, he, one_mul]
  have hb : ¬ EmptyCircumdisk S t b := by
    intro empty
    linarith only [radius_bound empty, eb', sq_nonneg t]
  unfold EmptyCircumdisk at hb
  push Not at hb
  obtain ⟨w, hwS, hw'⟩ := hb
  have front : 0 < e * w 1 := by
    by_contra! neg
    exact (not_le.mpr hw') (behind he neg ((le_abs_self _).trans (hp.trans_eq eb.symm)) (h w hwS))
  let A := (finite_near hw R o).toFinset.filter fun z => 0 < e * z 1
  have mem (z) : z ∈ A ↔ (z ∈ S ∧ z 0 ^ 2 + z 1 ^ 2 ≤ 4) ∧ 0 < e * z 1 := by
    simp [A, S]
  have mw : w ∈ A := (mem w).mpr ⟨⟨hwS, le_of_not_gt fun bad =>
    (not_le.mpr hw') (far bad ht eb'.le)⟩, front⟩
  obtain ⟨z, mz, least⟩ := Finset.exists_min_image A (cap t e) ⟨w, mw⟩
  obtain ⟨⟨hz, _⟩, above⟩ := (mem z).mp mz
  let a := e * cap t e z
  have ea : e * a = cap t e z := by
    rw [show e * a = e ^ 2 * cap t e z by unfold a; ring, he, one_mul]
  have upper (s) (hs : EmptyCircumdisk S t s) : e * s ≤ e * a :=
    ((cap_iff he above).mp (hs z hz)).trans_eq ea.symm
  have small : e * a ≤ 3 / 4 := by
    rw [ea, ← eb]
    exact (least w mw).trans (le_of_not_ge fun bad => (not_le.mpr hw') ((cap_iff he front).mpr bad))
  have ha : a ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    have hsq := sq_le_sq' ((abs_le.mp hp).1.trans (upper p h)) small
    rwa [mul_pow, he, one_mul] at hsq
  refine ⟨a, ?_, upper, z, hz, above, ?_⟩
  · intro u hu
    rcases lt_or_ge 4 (u 0 ^ 2 + u 1 ^ 2) with far' | near
    · exact far far' ht ha
    rcases le_or_gt (e * u 1) 0 with neg | pos
    · exact behind he neg (upper p h) (h u hu)
    · exact (cap_iff he pos).mpr (ea.trans_le (least u ((mem u).mpr ⟨⟨hu, near⟩, pos⟩)))
  · rw [cap, eq_div_iff (by positivity)] at ea
    have eq : e * a * (2 * (e * z 1)) = 2 * a * z 1 := by
      rw [show e * a * (2 * (e * z 1)) = 2 * a * z 1 * e ^ 2 by ring, he, mul_one]
    unfold onChordCircle
    linarith only [ea, eq]


/-- All centres giving empty disks through the endpoints form a closed
interval on the perpendicular bisector. At its two ends a third mark
lies on the circle, strictly below and strictly above the base respectively. -/
theorem empty_heights (hw : Wide P) (h : EmptyCircumdisk (localMarks P R o) t p) :
    ∃ l u : ℝ, l ≤ p ∧ p ≤ u ∧
      (∀ s, EmptyCircumdisk (localMarks P R o) t s ↔ l ≤ s ∧ s ≤ u) ∧
      (∃ z ∈ localMarks P R o, z 1 < 0 ∧ onChordCircle t l z) ∧
      (∃ w ∈ localMarks P R o, 0 < w 1 ∧ onChordCircle t u w) := by
  obtain ⟨u, hu, high, w, hw', above, cw⟩ := endpoint hw h (e := 1) (by norm_num)
  obtain ⟨l, hl, low, z, hz, below, cz⟩ := endpoint hw h (e := -1) (by norm_num)
  simp only [one_mul] at high above
  simp only [neg_one_mul, neg_le_neg_iff] at low below
  refine ⟨l, u, low p h, high p h, ?_, ⟨z, hz, by linarith, cz⟩, w, hw', above, cw⟩
  intro s
  refine ⟨fun hs => ⟨low s hs, high s hs⟩, ?_⟩
  rintro ⟨ls, su⟩ v hv
  rcases le_total (v 1) 0 with neg | pos
  · exact behind (e := 1) (by norm_num) (by simpa using neg) (by simpa using ls) (hl v hv)
  · exact behind (e := -1) (by norm_num) (by simpa using pos) (by simpa using su) (hu v hv)

open Real

/-- The signed height computed from a third point in the edge frame. -/
def chordHeight (t : ℝ) (z : Point 2) :=
  sideHeight t (√((z 0 + t / 2) ^ 2 + z 1 ^ 2)) (√((z 0 - t / 2) ^ 2 + z 1 ^ 2))
    (t * |z 1| / 2)

/-- Local existence of opposite vertices with precisely the two
signed disk conditions used in the mesh argument. -/
theorem paired_neighbours (hw : Wide P) (ht : 0 < t)
    (h : EmptyCircumdisk (localMarks P R o) t p) :
    ∃ z ∈ localMarks P R o, ∃ w ∈ localMarks P R o, 0 < z 1 ∧ w 1 < 0 ∧
      EmptyCircumdisk (localMarks P R o) t (chordHeight t z) ∧
      EmptyCircumdisk (localMarks P R o) t (-chordHeight t w) := by
  obtain ⟨l, u, lp, pu, hI, ⟨w, hw', below, cw⟩, z, hz, above, cz⟩ := empty_heights hw h
  refine ⟨z, hz, w, hw', above, below, ?_⟩
  rw [chordHeight, abs_of_pos above, chord_height ht above cz, chordHeight,
    abs_of_neg below, mul_neg, ← neg_mul, chord_height_below ht below cw, neg_neg]
  exact ⟨(hI u).mpr ⟨lp.trans pu, le_rfl⟩, (hI l).mpr ⟨le_rfl, lp.trans pu⟩⟩

end SquarePacking.Piercing.Planar
