module

public import SquarePacking.WastedSpace.CompressionAngles.Lower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four simultaneous populations under optimal-order compression -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.CompressionAngles

/-- Write k = x¹⁶. The intervals are disjoint. The first one includes
upright tiles, while the next three have positive lower endpoints. -/
theorem populations {C : ℝ} (hC : 0 < C) :
    ∃ B a b u v c : ℝ, 1 ≤ B ∧ 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧
      ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k),
      let x := (k : ℝ) ^ (1 / 16 : ℝ)
      P.StrictlyCompressed → P.waste ≤ C * x ^ 6 →
      B / x ^ 11 < 1 / (B * x ^ 10) ∧ B / x ^ 10 < a / x ^ 4 ∧ b / x ^ 4 < u / x ^ 2 ∧
      x ^ 32 / 2 ≤ P.tiltBand (-1) (B / x ^ 11) ∧
      c * x ^ 26 ≤ P.tiltBand (1 / (B * x ^ 10)) (B / x ^ 10) ∧
      c * x ^ 18 ≤ P.tiltBand (a / x ^ 4) (b / x ^ 4) ∧
      c * x ^ 12 ≤ P.tiltBand (u / x ^ 2) (v / x ^ 2) := by
  obtain ⟨B, hB, lo⟩ := low_bands hC
  obtain ⟨a, b, u, v, c, ha, ab, hu, uv, hc, hi⟩ := upper_bands hC
  have bp := zero_lt_one.trans_le hB
  have large : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  refine ⟨B, a, b, u, v, min (1 / (16 * B)) c, hB, ha, ab, hu, uv, lt_min (by positivity) hc, ?_⟩
  filter_upwards [large.eventually lo, large.eventually hi,
    large.eventually (eventually_gt_atTop (B ^ 2)), large.eventually (eventually_gt_atTop (B / a)),
    large.eventually (eventually_ge_atTop 1)] with k low high size gap hx
  intro n P x pack waste
  have xp : 0 < x := zero_lt_one.trans_le hx
  have eq : (k : ℝ) = x ^ 16 := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have size' : B ^ 2 * x ^ 15 < (k : ℝ) := by
    rw [eq, pow_succ x 15, mul_comm (x ^ 15)]
    exact mul_lt_mul_of_pos_right size (by positivity)
  obtain ⟨sep, first, second⟩ := low P size' pack waste
  obtain ⟨sep', third, last⟩ := high P eq pack waste
  have e1 : B * x ^ 5 / k = B / x ^ 11 := by rw [eq]; field_simp
  have e2 : B * x ^ 6 / k = B / x ^ 10 := by rw [eq]; field_simp
  have e3 : (k : ℝ) ^ 2 = x ^ 32 := by rw [eq, ← pow_mul]
  rw [e1] at sep
  rw [e1, e3] at first
  rw [e2, e3] at second
  refine ⟨sep, ?_, sep', first, ?_, (mul_le_mul_of_nonneg_right (min_le_right _ c)
    (by positivity)).trans third, (mul_le_mul_of_nonneg_right (min_le_right _ c)
    (by positivity)).trans last⟩
  · have h := (div_lt_iff₀ ha).mp (lt_of_lt_of_le gap (le_self_pow₀ hx (by decide : 6 ≠ 0)))
    field_simp
    linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ c) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos xp 6)
    linarith only [second]

/-- Tiles missed by a chosen set of absolute inclinations. -/
def outside {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (S : Finset ℝ) : ℕ :=
  (Finset.univ.filter fun i => (P.tile i).inclination ∉ S).card

theorem hit {L : ℝ} {n : ℕ} {P : Packing (Fin n) L L} {S : Finset ℝ} {l u : ℝ}
    (h : (outside P S : ℝ) < P.tiltBand l u) : ∃ t ∈ S, l < t ∧ t ≤ u := by
  by_contra! miss
  apply not_le.mpr h
  norm_cast
  apply Finset.card_le_card
  intro i hi
  obtain ⟨mem, lt, le⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨mem, fun hs => (miss _ hs lt).not_ge le⟩

/-- Even an optimally chosen list of one, two or three inclinations
misses many tiles. The list may depend on the entire packing. -/
theorem outside_bounds {C : ℝ} (hC : 0 < C) :
    ∃ d > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k),
      let x := (k : ℝ) ^ (1 / 16 : ℝ)
      P.StrictlyCompressed → P.waste ≤ C * x ^ 6 → ∀ S : Finset ℝ,
      (S.card ≤ 1 → d * x ^ 26 ≤ outside P S) ∧
      (S.card ≤ 2 → d * x ^ 18 ≤ outside P S) ∧
      (S.card ≤ 3 → d * x ^ 12 ≤ outside P S) := by
  obtain ⟨B, a, b, u, v, c, _, _, _, _, _, hc, ready⟩ := populations hC
  let d := min (1 / 2 : ℝ) c
  have dp : 0 < d := lt_min (by norm_num) hc
  refine ⟨d, dp, ?_⟩
  filter_upwards [ready, eventually_ge_atTop 1] with k bounds hk
  intro n P x pack waste S
  obtain ⟨ab, bc, cd, first, second, third, last⟩ := bounds P pack waste
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have xp := zero_lt_one.trans_le hx
  have step {i j : ℕ} (h : i ≤ j) : d * x ^ i ≤ d * x ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx h) dp.le
  have lift (i : ℕ) : d * x ^ i ≤ c * x ^ i :=
    mul_le_mul_of_nonneg_right (min_le_right _ c) (by positivity)
  have h1 : d * x ^ 26 ≤ P.tiltBand (-1) (B / x ^ 11) :=
    (step (show 26 ≤ 32 by decide)).trans ((mul_le_mul_of_nonneg_right
      (min_le_left _ _) (pow_nonneg xp.le 32)).trans (by linarith only [first]))
  have h2 := (lift 26).trans second
  have h3 := (lift 18).trans third
  have h4 := (lift 12).trans last
  have p12 (h : (outside P S : ℝ) < d * x ^ 26) :
      ∃ i ∈ S, ∃ j ∈ S, i < j ∧ j ≤ B / x ^ 10 := by
    obtain ⟨i, hi, _, ir⟩ := hit (h.trans_le h1)
    obtain ⟨j, hj, jl, jr⟩ := hit (h.trans_le h2)
    exact ⟨i, hi, j, hj, (ir.trans_lt ab).trans jl, jr⟩
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · by_contra! h
    obtain ⟨i, hi, j, hj, ij, _⟩ := p12 h
    exact (by decide : ¬2 ≤ (1 : ℕ)) ((two hi hj ij).trans hs)
  · by_contra! h
    obtain ⟨i, hi, j, hj, ij, jr⟩ := p12 (h.trans_le (step (by decide)))
    obtain ⟨l, hl, ll, _⟩ := hit (h.trans_le h3)
    exact (by decide : ¬3 ≤ (2 : ℕ)) ((three hi hj hl ij ((jr.trans_lt bc).trans ll)).trans hs)
  · by_contra! h
    obtain ⟨i, hi, j, hj, ij, jr⟩ := p12 (h.trans_le (step (by decide)))
    obtain ⟨l, hl, ll, lr⟩ := hit (h.trans_le ((step (by decide)).trans h3))
    obtain ⟨m, hm, ml, _⟩ := hit (h.trans_le h4)
    exact (by decide : ¬4 ≤ (3 : ℕ))
      ((four hi hj hl hm ij ((jr.trans_lt bc).trans ll) ((lr.trans_lt cd).trans ml)).trans hs)

/-- Restrict the packing to a list of inclinations and count the discarded tiles. -/
theorem retain {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (S : Finset ℝ) :
    ∃ (m : ℕ) (Q : Packing (Fin m) L L),
      (∀ i, (Q.tile i).inclination ∈ S) ∧ (m : ℝ) + outside P S = n := by
  let keep := Finset.univ.filter fun i => (P.tile i).inclination ∈ S
  let f : Fin keep.card → Fin n := fun i => (keep.equivFin.symm i).val
  have inj : Function.Injective f := Subtype.val_injective.comp keep.equivFin.symm.injective
  let Q : Packing (Fin keep.card) L L :=
    ⟨fun i => P.tile (f i), fun i => P.contained (f i), fun _ _ hij => P.disjoint (inj.ne hij)⟩
  have count : keep.card + outside P S = n := by
    simpa [keep, outside] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i => (P.tile i).inclination ∈ S)
  have total : (keep.card : ℝ) + outside P S = n := by exact_mod_cast count
  exact ⟨_, Q, fun i => (Finset.mem_filter.mp (keep.equivFin.symm i).property).2, total⟩

/-- Delete the tiles missed by S, then apply the three-inclination
obstruction. This also works above the optimal deletion scale. -/
theorem exception_cost :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → L < k → ∀ S : Finset ℝ, S.card ≤ 3 →
      c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n + outside P S := by
  obtain ⟨c, hc, ready⟩ := three_inclinations
  refine ⟨c, hc, ?_⟩
  filter_upwards [ready] with k force
  intro L n P hl lt S few
  obtain ⟨_, Q, inside, total⟩ := retain P S
  have cover : (Finset.univ.image fun i => (Q.tile i).inclination) ⊆ S := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact inside i
  linarith only [total, force Q hl lt ((Finset.card_le_card cover).trans few)]

end SquarePacking.WastedSpace.CompressionAngles
