module

public import SquarePacking.StripMeasure.Profile

/-! # The contact square for the original corner score

Here the line densities are 1/2 and the two local point weights are
9/20 and 1/2. These are distinct from the strip measure in Section 5.
The coordinate checks in verification/external/planar/contact.py supply
the cap profile, the two chord lengths and the point incidences.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.StripMeasure.Contact
open MeasureTheory

theorem small_parameter {a b ε : ℝ} (ha : 3 < a) (hb : 2 < b) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 50 ∧ t < 10 * (a - 3) ∧ t < b - 2 ∧ t < ε := by
  obtain ⟨t,ht,hm⟩ := exists_between (show 0 < min (1 / 50 : ℝ)
    (min (10 * (a - 3)) (min (b - 2) ε)) by
      simp only [lt_min_iff]; exact ⟨by norm_num,by linarith,by linarith,he⟩)
  simp only [lt_min_iff] at hm
  exact ⟨t,ht,hm.1.le,hm.2⟩

def width (t h : ℝ) := (1 + t ^ 2) * (1 - h / t)

theorem cap {t : ℝ} (ht : 0 < t) :
    (∫ h in 0..t, width t h) = t * (1 + t ^ 2) / 2 := by
  have hi : IntervalIntegrable (fun h => h / t) volume 0 t :=
    (continuous_id.div_const t).intervalIntegrable ..
  unfold width
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_div,integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

def score (area horizontal vertical : ℝ) (contact : Bool) :=
  area + (horizontal + vertical) / 2 + 9 / 20 + if contact then 1 / 2 else 0

/-- The contact square pays for the boundary atom. A subset retaining the
other atom but missing this one has score strictly below one. -/
theorem scores {t A X Y : ℝ} (ht : 0 < t) (h : t ≤ 1 / 50)
    (area : A ≤ ∫ z in 0..t, width t z) (hor : X ≤ 1 + t ^ 2) (vert : Y ≤ t) :
    1 < score (∫ z in 0..t, width t z) (1 + t ^ 2) t true ∧
    score A X Y false ≤ 242551 / 250000 ∧ score A X Y false < 1 := by
  rw [cap ht] at area ⊢
  simp only [score, ite_true, Bool.false_eq_true, ite_false]
  have sq := pow_le_pow_left₀ ht.le h 2
  have cube := pow_le_pow_left₀ ht.le h 3
  have pos := pow_nonneg ht.le 3
  constructor
  · linarith [sq_nonneg t]
  constructor <;> linarith

end SquarePacking.StripMeasure.Contact
