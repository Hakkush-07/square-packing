module

public import SquarePacking.Piercing.Planar.Triangle.Bounds
public import SquarePacking.Piercing.Planar.Triangle.Obtuse

/-! # The sharp score bound for short triangles

For an acute triangle with sides at most one the overlap identity is exact
in every orientation. Equality reduces to the maximum area of a triangle
with these side bounds. A right or obtuse triangle has a strict gap.
-/

@[expose] public section
noncomputable section

open Real
namespace SquarePacking.Piercing.Planar.Face

private theorem short_area (T : Face) (hc : T.c ≤ 1) :
    T.A ≤ √3 / 4 ∧ (T.A = √3 / 4 ↔ T.a = 1 ∧ T.b = 1 ∧ T.c = 1) := by
  have unit {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) : t ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ lo hi 2
  have ha := unit T.nonneg (T.ab.trans (T.bc.trans hc))
  have hb := unit (T.nonneg.trans T.ab) (T.bc.trans hc)
  have hc' := unit T.c_nonneg hc
  have sq : 16 * T.A ^ 2 ≤ T.a ^ 2 + T.b ^ 2 + T.c ^ 2 := by
    have hh := T.heron
    unfold Heron at hh
    linarith only [hh, sq_nonneg (T.a ^ 2 - T.b ^ 2), sq_nonneg (T.a ^ 2 - T.c ^ 2),
      sq_nonneg (T.b ^ 2 - T.c ^ 2), mul_le_mul_of_nonneg_left ha (sq_nonneg T.a),
      mul_le_mul_of_nonneg_left hb (sq_nonneg T.b), mul_le_mul_of_nonneg_left hc' (sq_nonneg T.c)]
  have root : (√3 / 4) ^ 2 = 3 / 16 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  refine ⟨le_of_sq_le_sq (by linarith only [sq, ha, hb, hc', root]) (by positivity), ?_⟩
  constructor
  · intro eq
    rw [eq, root] at sq
    have full {t : ℝ} (ht : 0 ≤ t) (he : t ^ 2 = 1) : t = 1 :=
      (sq_eq_sq₀ ht zero_le_one).mp (by simpa using he)
    exact ⟨full T.nonneg (by linarith only [sq, ha, hb, hc']),
      full (T.nonneg.trans T.ab) (by linarith only [sq, ha, hb, hc']),
      full T.c_nonneg (by linarith only [sq, ha, hb, hc'])⟩
  · rintro ⟨a, b, c⟩
    have hh := T.heron
    rw [Heron, a, b, c] at hh
    exact (sq_eq_sq₀ T.pos.le (by positivity : 0 ≤ √3 / 4)).mp (by linarith only [hh, root])

private theorem short_acute (T : Face) (hc : T.c ≤ 1) (acute : T.c ^ 2 < T.a ^ 2 + T.b ^ 2) :
    T.S = 1 - 2 * T.A := by
  have h : T.contribution = fun _ => 1 - 2 * T.A := by
    funext θ
    refine acute_overlap (T.u_nonneg θ) (T.v_nonneg θ) (T.u_balance θ) (T.v_balance θ)
      (T.projections_heron θ) T.pos (T.acute_angles acute θ) ?_
    intro i
    rw [sideSq, T.length_sq]
    simpa using pow_le_pow_left₀ (T.side_nonneg i) ((T.side_le i).trans hc) 2
  rw [← T.mean_contribution, h, mean_const]

/-- Among triangles with longest side at most one, only the equilateral
triangle of side one realizes the sharp score. -/
theorem short_score (T : Face) (hc : T.c ≤ 1) :
    1 - √3 / 4 ≤ T.score ∧ (T.score = 1 - √3 / 4 ↔ T.a = 1 ∧ T.b = 1 ∧ T.c = 1) := by
  have zero : T.correction = 0 := triangleCharge_eq_zero_of_short T.ab T.bc hc
  rw [score, zero, add_zero]
  rcases lt_or_ge (T.c ^ 2) (T.a ^ 2 + T.b ^ 2) with acute | obtuse
  · obtain ⟨bound, sharp⟩ := short_area T hc
    rw [short_acute T hc acute, ← sharp]
    exact ⟨by linarith only [bound], by constructor <;> intro h <;> linarith only [h]⟩
  · have gap : 1 - √3 / 4 < T.A + T.S := by
      unfold S
      linarith only [T.f_le_g, obtuse_gap T.nonneg T.ab T.bc hc T.pos T.radius obtuse]
    refine ⟨gap.le, iff_of_false gap.ne' ?_⟩
    rintro ⟨a, b, c⟩
    norm_num [a, b, c] at obtuse

end SquarePacking.Piercing.Planar.Face
