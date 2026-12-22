module

public import SquarePacking.WastedSpace.TiltScales.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forcing two disjoint populations of tilted tiles

Write x = L^(1/5). If boundary discrepancy or small-angle energy is at
least a constant times x⁵, apply the same estimate twice, each time
making one of its two intervals empty.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

private theorem residual {x E C A δ q a b y z K M N : ℝ}
    (hx : 1 ≤ x) (he : 0 ≤ E) (waste : E ≤ C * x ^ 3)
    (hA : 0 < A) (hq : 0 < q) (small : 6 * A * q ≤ δ)
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hz : 0 < z)
    (unit : 1 ≤ q * x) (axial : C ≤ q * a) (rate : b * C ^ 2 ≤ q)
    (loss : y ^ 2 * C ^ 2 ≤ q * x) (stop : z * C ^ 2 ≤ q * y) (hn : 0 ≤ N)
    (bound : x ^ 5 * δ ≤ A * (1 + E / (a / x ^ 2) + b / x * E ^ 2 +
      (y / x) ^ 2 * E ^ 2 + z / x ^ 2 / (y / x) * E ^ 2 +
      z / x ^ 2 * E * (N * (K * (y / x)) ^ 2) + M * (2 * (a / x ^ 2)) ^ 2)) :
    q * x ^ 9 ≤ z * C * (K * y) ^ 2 * x ^ 3 * N + (2 * a) ^ 2 * M := by
  have xp := zero_lt_one.trans_le hx
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left (he.trans waste) (by positivity)
  have budget : 1 + E / (a / x ^ 2) + b / x * E ^ 2 + (y / x) ^ 2 * E ^ 2 +
      z / x ^ 2 / (y / x) * E ^ 2 ≤ 5 * (q * x ^ 5) := by
    have u : 1 ≤ q * x ^ 5 := unit.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hx (by decide : 5 ≠ 0)) hq.le)
    have i : E / (a / x ^ 2) ≤ q * x ^ 5 := by
      rw [div_div_eq_mul_div, div_le_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_right waste (sq_nonneg x),
        mul_le_mul_of_nonneg_right axial (by positivity : 0 ≤ x ^ 5)]
    have w := pow_le_pow_left₀ he waste 2
    have j : b / x * E ^ 2 ≤ q * x ^ 5 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ xp]
      linarith only [mul_le_mul_of_nonneg_left w hb.le,
        mul_le_mul_of_nonneg_right rate (by positivity : 0 ≤ x ^ 6)]
    have k : (y / x) ^ 2 * E ^ 2 ≤ q * x ^ 5 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg y),
        mul_le_mul_of_nonneg_right loss (by positivity : 0 ≤ x ^ 6)]
    have m : z / x ^ 2 / (y / x) * E ^ 2 ≤ q * x ^ 5 := by
      rw [show z / x ^ 2 / (y / x) = z / (y * x) by field_simp, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left w hz.le,
        mul_le_mul_of_nonneg_right stop (by positivity : 0 ≤ x ^ 6)]
    linarith only [u, i, j, k, m]
  have rem : q * x ^ 5 ≤ z / x ^ 2 * E * (N * (K * (y / x)) ^ 2) + M * (2 * (a / x ^ 2)) ^ 2 := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [bound, mul_le_mul_of_nonneg_left budget hA.le,
      mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ x ^ 5)]
  calc
    _ = q * x ^ 5 * x ^ 4 := by ring
    _ ≤ (z / x ^ 2 * (C * x ^ 3) * (N * (K * (y / x)) ^ 2) +
        M * (2 * (a / x ^ 2)) ^ 2) * x ^ 4 := by
      apply (mul_le_mul_of_nonneg_right rem (by positivity : 0 ≤ x ^ 4)).trans
      gcongr
    _ = _ := by field_simp

/-- At an independent scale x, a lower bound of order x⁵ for the sum of
boundary discrepancy and truncated energy forces two populations. We use
x = L^(1/5) away from integers and x = k^(1/8) under strict compression. -/
theorem TiltScales.populations_at_scale {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) (B : ℝ) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      ∀ x : ℝ,
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 3 →
      x ^ 5 * δ ≤ L * integerDistance L + P.smallAngleEnergy (B / x ^ 2) →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨A, hA, K, hK, η, hη, defect⟩ := TiltScales.energy_and_defect_bands
  let q := δ / (6 * A)
  have hq : 0 < q := by unfold q; positivity
  have small : 6 * A * q ≤ δ := (mul_div_cancel₀ _ (by positivity : 6 * A ≠ 0)).le
  -- The Fourier and rate cutoffs are a/x² and b/x in both applications.
  let a := max B (C / q)
  let b := q / C ^ 2
  have ha : 0 < a := lt_max_of_lt_right (by positivity)
  have hb : 0 < b := by unfold b; positivity
  have axial : C ≤ q * a := by
    rw [mul_comm, ← div_le_iff₀ hq]
    exact le_max_right ..
  have rate : b * C ^ 2 ≤ q := (div_mul_cancel₀ _ (by positivity : C ^ 2 ≠ 0)).le
  let z := min a (q * b / C ^ 2)
  let Y := b + 2 * a * C ^ 2 / q
  have hz : 0 < z := by unfold z; positivity
  have zl : z < 2 * a := (min_le_left ..).trans_lt (by linarith)
  have by' : b < Y := lt_add_of_pos_right _ (by positivity)
  have hy := hb.trans by'
  let c₁ := q / (2 * a) ^ 2
  let c₂ := q / (2 * a * C * (K * Y) ^ 2)
  have hc₁ : 0 < c₁ := by unfold c₁; positivity
  have hc₂ : 0 < c₂ := by unfold c₂; positivity
  let X := max (max 1 (1 / q)) (max (max (a / b) (Y / η))
    (max (Y ^ 2 * C ^ 2 / q) (2 * a / (K * b) + 1)))
  have hX : 0 < X := lt_max_of_lt_left (lt_max_of_lt_left one_pos)
  refine ⟨z, 2 * a, K * b, K * Y, min c₁ c₂, X, hz, zl, mul_pos hK hb,
    mul_lt_mul_of_pos_left by' hK, lt_min hc₁ hc₂, hX, ?_⟩
  intro L n P x hl hx waste start
  obtain ⟨hx, upper⟩ := max_le_iff.mp hx
  obtain ⟨one, unit⟩ := max_le_iff.mp hx
  obtain ⟨bounds, upper⟩ := max_le_iff.mp upper
  obtain ⟨order, cap⟩ := max_le_iff.mp bounds
  obtain ⟨loss, sep⟩ := max_le_iff.mp upper
  have xp := zero_lt_one.trans_le one
  have lp := zero_lt_one.trans_le hl
  have pair (y w : ℝ) (low : b ≤ y) (high : y ≤ Y) (hw : 0 < w) (stop : w * C ^ 2 ≤ q * y) :
      q * x ^ 9 ≤ w * C * (K * y) ^ 2 * x ^ 3 * P.tiltBand (K * b / x) (K * y / x) +
        (2 * a) ^ 2 * P.tiltBand (w / x ^ 2) (2 * a / x ^ 2) := by
    have yp := hb.trans_le low
    have le : a / x ^ 2 ≤ b / x := by
      rw [div_le_div_iff₀ (by positivity) xp]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp order) xp.le]
    have cap' : y / x ≤ η := by
      rw [div_le_iff₀ xp]
      linarith only [high, (div_le_iff₀ hη).mp cap]
    have loss' : y ^ 2 * C ^ 2 ≤ q * x := by
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ yp.le high 2) (sq_nonneg C)).trans
      linarith only [(div_le_iff₀ hq).mp loss]
    have inc : P.smallAngleEnergy (B / x ^ 2) ≤ P.smallAngleEnergy (a / x ^ 2) :=
      P.monotone_smallAngleEnergy (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg x))
    have paid := (start.trans (add_le_add le_rfl inc)).trans
      (defect P hl (by positivity) le (div_le_div_of_nonneg_right low xp.le)
        cap' (show 0 < w / x ^ 2 by positivity))
    apply residual one (P.waste_nonneg lp.le lp.le) waste hA hq small ha hb yp hw
      (by linarith only [(div_le_iff₀ hq).mp unit]) axial rate loss' stop (Nat.cast_nonneg _)
    simpa only [mul_div_assoc] using paid
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) xp]
    have lt := (div_lt_iff₀ (mul_pos hK hb)).mp
      (show 2 * a / (K * b) < x by linarith only [sep])
    linarith only [mul_lt_mul_of_pos_right lt xp]
  · -- Empty the larger interval by matching the velocity and rate.
    have first := pair b z le_rfl by'.le hz
      ((le_div_iff₀ (by positivity)).mp (min_le_right ..))
    rw [Packing.tiltBand_self, Nat.cast_zero, mul_zero, zero_add] at first
    apply (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity : 0 ≤ x ^ 9)).trans
    unfold c₁
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ ((2 * a) ^ 2)]
    exact first
  · -- Empty the smaller interval by testing the entire Fourier cutoff.
    have stop : 2 * a * C ^ 2 ≤ q * Y := by
      have g : 2 * a * C ^ 2 / q ≤ Y := le_add_of_nonneg_left hb.le
      linarith only [(div_le_iff₀ hq).mp g]
    have second := pair Y (2 * a) by'.le le_rfl (by positivity) stop
    rw [Packing.tiltBand_self, Nat.cast_zero, mul_zero, add_zero] at second
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity : 0 ≤ x ^ 6)).trans
    unfold c₂
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos xp 3)
    linarith only [second]

/-- A linear lower bound on either boundary discrepancy or energy at
the first scale forces both populations by the same two interval tests. -/
theorem TiltScales.populations_of_energy {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) (B : ℝ) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 3 →
      L * δ ≤ L * integerDistance L + P.smallAngleEnergy (B / x ^ 2) →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨a,b,u,v,c,X,ha,ab,hu,uv,hc,hX,H⟩ := populations_at_scale hC hd B
  refine ⟨a,b,u,v,c,X,ha,ab,hu,uv,hc,hX,?_⟩
  intro L n P x hl hx waste start
  have eq : x ^ 5 = L := by
    unfold x
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hl)]
    norm_num
  exact H P x hl hx waste (by rw [eq]; exact start)

/-- For waste at most C L^(3/5) away from the integers, disjoint inclination
intervals of orders L^(-2/5) and L^(-1/5) must contain at least c L^(9/5)
and c L^(6/5) tiles respectively. No restriction on orientations is imposed. -/
theorem simultaneous_tilt_populations {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 3 →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, hX, pair⟩ :=
    TiltScales.populations_of_energy hC hd 0
  refine ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, hX, ?_⟩
  intro L n P x hl large dist waste
  exact pair P hl large waste ((mul_le_mul_of_nonneg_left dist (zero_le_one.trans hl)).trans
    (le_add_of_nonneg_right (P.smallAngleEnergy_nonneg _)))

end SquarePacking.WastedSpace
