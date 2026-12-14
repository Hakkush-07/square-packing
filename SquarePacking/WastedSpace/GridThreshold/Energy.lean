module

public import AboveInt.SlitEnergy

/-! # Angular energy outside the smooth cutoff

The threshold proof puts a weight `b i` on each squared inclination. Daniel's
estimate on the large inclinations also controls the complement of this cutoff.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

def cutoffEnergy {ι : Type*} [Fintype ι] {a b : ℝ} (P : Packing ι a b) (weight : ι → ℝ) : ℝ :=
  ∑ i, weight i * (P.tile i).inclination ^ 2

/-- The angular energy discarded by any such cutoff is at most a constant
times the square of the uncovered area outside the slits. -/
theorem exists_cutoffEnergy_tail_bound :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (ι : Type*) [Fintype ι] {a b ε : ℝ} (P : Packing ι a b), 0 ≤ a → 0 ≤ b →
      0 ≤ ε → ε ≤ η → ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ i, (P.tile i).inclination < 2 * AboveInt.slitThresholdConst * ε → w i = 1) →
      0 ≤ P.angularEnergy - cutoffEnergy P w ∧
        P.angularEnergy - cutoffEnergy P w ≤ C * (AboveInt.nonSlitWaste P ε) ^ 2 := by
  obtain ⟨η, C, hη, hC, hlarge⟩ := AboveInt.exists_largeSlitEnergy_le_sq
  refine ⟨η, C, hη, hC, fun ι _ a b ε P ha hb hε hε' w hw₀ hw₁ hone => ?_⟩
  rw [Packing.angularEnergy, cutoffEnergy, ← Finset.sum_sub_distrib]
  have hid (i : ι) : (P.tile i).inclination ^ 2 - w i * (P.tile i).inclination ^ 2 =
      (1 - w i) * (P.tile i).inclination ^ 2 := by ring
  simp_rw [hid]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hw₁ i)) (sq_nonneg _),
    le_trans ?_ (hlarge ι P ha hb hε hε')⟩
  apply Finset.sum_le_sum
  intro i _
  split
  · exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [hw₀ i])
  · rename_i h
    simp [hone i (lt_of_not_ge h)]

/-- Close the estimates in Sections 7–8 of *One more square above a grid*.
Here `E` is waste, `A` is total angular energy and `X` is its retained part.
The same constant works at every board size. The four inputs are the first
Fourier bound after absorption, the cutoff tail, the axial test with the
exceptional count, and the cost of at least one extra tile. -/
theorem waste_scale_of_energy_estimates {D : ℝ} (hD : 1 ≤ D) :
    ∃ δ > (0 : ℝ), ∀ {ε E A X : ℝ}, 0 < ε → ε < δ → 0 ≤ E → 0 ≤ X → X ≤ A →
      X ≤ D * (1 + E + ε * E ^ 2) →
      A - X ≤ D * (ε * X) ^ 2 →
      X ≤ D * (E + (A - X) + ε ^ 2 * (E + A) ^ 2) →
      1 ≤ D * ε ^ 3 * (E + A) ^ 2 → δ ≤ ε ^ (3 / 2 : ℝ) * E := by
  let L := 1 + 6 * D
  have hD₀ := zero_lt_one.trans_le hD
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := min 1 (min (1 / (12 * D ^ 3)) (1 / (8 * D * L)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hd₁ : δ ≤ 1 := min_le_left ..
  have hd₂ : δ * (12 * D ^ 3) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  have hd₃ : δ * (8 * D * L) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨δ, hδ, fun {ε E A X} he heδ hE hX hXA hfourier htail haxial hextra => ?_⟩
  by_contra! hsmall
  let ρ := ε ^ (3 / 2 : ℝ) * E
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  change ρ < δ at hsmall
  have he₁ := (heδ.trans_le hd₁).le
  have hsquare : ρ ^ 2 = ε ^ 3 * E ^ 2 := by
    dsimp [ρ]
    rw [mul_pow, ← Real.rpow_natCast (ε ^ (3 / 2 : ℝ)), ← Real.rpow_mul he.le]
    norm_num
  have heSq : ε ^ 2 ≤ δ := (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)] : ε ^ 2 ≤ ε)
    |>.trans heδ.le
  have hεE : ε ^ 2 * E ≤ δ := by
    apply le_trans _ hsmall.le
    apply mul_le_mul_of_nonneg_right _ hE
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hrhoSq : ρ ^ 2 ≤ δ := by
    nlinarith only [mul_nonneg hρ (sub_nonneg.mpr (hsmall.le.trans hd₁)), hsmall.le]
  have hxscale : ε ^ 2 * X ≤ 3 * D * δ := calc
    _ ≤ ε ^ 2 * (D * (1 + E + ε * E ^ 2)) :=
      mul_le_mul_of_nonneg_left hfourier (sq_nonneg _)
    _ = D * (ε ^ 2 + ε ^ 2 * E + ρ ^ 2) := by rw [hsquare]; ring
    _ ≤ _ := by
      have hsum := add_le_add (add_le_add heSq hεE) hrhoSq
      nlinarith only [mul_le_mul_of_nonneg_left hsum hD₀.le]
  have hcoeff : D ^ 2 * (ε ^ 2 * X) ≤ 1 / 4 := by
    nlinarith only [hd₂, mul_le_mul_of_nonneg_left hxscale (sq_nonneg D)]
  have hdiscard : D * (A - X) ≤ X / 4 := calc
    _ ≤ D * (D * (ε * X) ^ 2) := mul_le_mul_of_nonneg_left htail hD₀.le
    _ = (D ^ 2 * (ε ^ 2 * X)) * X := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcoeff hX]
  have hA : A ≤ 2 * X := by
    linarith only [hdiscard, mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr hXA), hX]
  have hsum : 0 ≤ E + A := add_nonneg hE (hX.trans hXA)
  have hscale : D * (ε ^ 2 * (E + A)) ≤ 1 / 8 := by
    have hEA : ε ^ 2 * (E + A) ≤ L * δ := by
      dsimp [L]
      nlinarith only [hεE, hxscale, mul_le_mul_of_nonneg_left hA (sq_nonneg ε)]
    nlinarith only [hd₃, mul_le_mul_of_nonneg_left hEA hD₀.le]
  have hfinal : E + A ≤ L * E := by
    have hs := mul_le_mul_of_nonneg_right hscale hsum
    have hxE : X ≤ 3 * D * E := by
      nlinarith only [haxial, hdiscard, hs, hA, mul_le_mul_of_nonneg_right hD hE]
    dsimp [L]
    linarith only [hxE, hA]
  have h₁ : 1 ≤ D * (L * ρ) ^ 2 := calc
    _ ≤ D * ε ^ 3 * (E + A) ^ 2 := hextra
    _ ≤ D * ε ^ 3 * (L * E) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum hfinal 2) (by positivity)
    _ = _ := by rw [mul_pow L ρ, hsquare]; ring
  have hbound : D * (L * ρ) ≤ 1 / 8 := by
    nlinarith only [hd₃, mul_le_mul_of_nonneg_left hsmall.le (mul_nonneg hD₀.le hL.le)]
  have hsq := pow_le_pow_left₀ (mul_nonneg hD₀.le (mul_nonneg hL.le hρ)) hbound 2
  nlinarith only [h₁, hsq, mul_nonneg (mul_nonneg hD₀.le (sub_nonneg.mpr hD))
    (sq_nonneg (L * ρ))]

end SquarePacking.WastedSpace
