module

public import SquarePacking.WastedSpace.NonintegerOptima.Separated
public import SquarePacking.WastedSpace.TwoOrientationBelow
public import SquarePacking.WastedSpace.BoundaryCost
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Height and shortfall bounds for two absolute inclinations -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open TwoOrientationBelow

/-- The middle-height test only requires a linear energy bound when
E² ≤ L. The remaining cases already satisfy the height estimate. -/
private theorem height_of_energy {D : ℝ} (hd : 0 < D) :
    ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L)
      {r a b : ℝ}, 1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste →
      0 ≤ a → 0 < b → a ≤ b → (∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b) →
      P.waste / b ≤ d * L → a ^ 2 * L ^ 2 ≤ D * (P.waste + P.waste ^ 3 / L) →
      L ≤ C * P.waste ^ 2 := by
  obtain ⟨A, K, δ, d, hA, hK, hδ, hp, height⟩ := height_bound
  obtain ⟨J, hJ, cost⟩ := section_cost hK hδ
  let B := 2 * D
  have hB : 0 < B := by unfold B; positivity
  let C := A * (1 + Real.sqrt B * (J + B))
  refine ⟨d, hp, max 1 C, lt_max_of_lt_left one_pos, ?_⟩
  intro L k n P r a b hl side hr half big ha hb ab pair small energy
  rcases le_total L (P.waste ^ 2) with done | few
  · exact done.trans (le_mul_of_one_le_left (sq_nonneg _) (le_max_left ..))
  have lp := zero_lt_one.trans_le hl
  have he := zero_lt_one.trans_le big
  have low : a ^ 2 * L ^ 2 ≤ B * P.waste := by
    have le : P.waste ^ 3 / L ≤ P.waste := (div_le_iff₀ lp).mpr
      (by linarith [mul_le_mul_of_nonneg_left few he.le])
    unfold B
    linarith [mul_le_mul_of_nonneg_left le hd.le]
  have cap (i) : (P.tile i).inclination ≤ b := (pair i).elim (fun h => h.trans_le ab) Eq.le
  have sep (i) := (pair i).imp Eq.le Eq.ge
  obtain ⟨t, ht, td, q⟩ := cost P hl big ha cap sep
  have h := height P hl (k := k) (by linarith) (by linarith) big ha hb
    (by linarith only [(div_le_iff₀ hb).mp small] : P.waste ≤ d * b * L) sep ht td
  have sq := Real.sq_sqrt he.le
  have x : a * L ≤ Real.sqrt B * Real.sqrt P.waste := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rwa [mul_pow, mul_pow, sq, Real.sq_sqrt hB.le]
  have y : P.waste / t + P.smallAngleEnergy (K * t) ≤
      (J + B) * (P.waste * Real.sqrt P.waste) := by
    have h₁ := le_mul_of_one_le_right he.le (Real.one_le_sqrt.mpr big)
    linarith only [q, low, mul_le_mul_of_nonneg_left h₁ hB.le]
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  calc
    _ ≤ A * (P.waste ^ 2 + (Real.sqrt B * Real.sqrt P.waste) *
        ((J + B) * (P.waste * Real.sqrt P.waste))) := by
      have := P.smallAngleEnergy_nonneg (K * t)
      gcongr
    _ = C * P.waste ^ 2 := by
      dsimp [C]
      linarith only [congrArg (fun z => A * Real.sqrt B * (J + B) * P.waste * z) sq]

private theorem shortfall {D : ℝ} (hd : 0 < D) :
    ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L)
      {r a b : ℝ}, 1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste →
      0 < b → b ≤ 1 → (∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b) →
      P.waste / b ≤ d * L → a ^ 2 * L ^ 2 ≤ D * (P.waste + P.waste ^ 3 / L) →
      r * L ≤ C * (P.waste + P.waste ^ 3 / L) := by
  obtain ⟨A, K, δ, hA, hK, hδ, phase⟩ := exists_boundaryPhaseCost
  let t := min δ (1 / (2 * K))
  have tp : 0 < t := by unfold t; positivity
  refine ⟨t / (2 * A), by positivity, 2 * A * (1 + D), by positivity, ?_⟩
  intro L k n P r a b hl side hr half big hb one pair gap energy
  have lp := zero_lt_one.trans_le hl
  have he := zero_lt_one.trans_le big
  have bound := (phase lp lp P (t * b) (by positivity)
    ((mul_le_of_le_one_right tp.le one).trans (min_le_left ..))).1
  have sm : K * (t * b) < b := by
    have le := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp
      (show t ≤ 1 / (2 * K) from min_le_right ..)
    linarith [mul_le_mul_of_nonneg_right le hb.le]
  have cap := (truncated P sm (fun i => (pair i).imp_right Eq.ge) lp.le).trans energy
  have low := (boundaryPhaseDefect_bounds L).1
  rw [distance_below hl side hr half] at low
  have pos : 0 ≤ boundaryPhaseDefect L := by linarith
  have charge : A * (boundaryPhaseDefect L * P.waste / (t * b)) ≤
      boundaryPhaseDefect L * L / 2 := by
    have loss : A * (P.waste / b) ≤ t * L / 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at gap
      linarith only [gap]
    rw [show A * (boundaryPhaseDefect L * P.waste / (t * b)) =
      boundaryPhaseDefect L * (A * (P.waste / b)) / t by ring]
    apply (div_le_iff₀ tp).mpr
    linarith only [mul_le_mul_of_nonneg_left loss pos]
  linarith only [bound, charge, mul_le_mul_of_nonneg_left cap hA.le,
    mul_le_mul_of_nonneg_right low lp.le, mul_nonneg pos lp.le,
    show 0 ≤ A * (P.waste ^ 3 / L) by positivity]

private theorem two_values {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {S : Finset ℝ}
    (size : S.card ≤ 2) (cover : ∀ i, (P.tile i).inclination ∈ S) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      ∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b := by
  by_cases h : Nonempty (Fin n)
  · obtain ⟨i, _, lo⟩ := Finset.exists_min_image Finset.univ
      (fun i => (P.tile i).inclination) (Finset.univ_nonempty_iff.mpr h)
    obtain ⟨j, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => (P.tile i).inclination) (Finset.univ_nonempty_iff.mpr h)
    refine ⟨_, _, (P.tile i).inclination_nonneg, lo j (Finset.mem_univ _),
      by linarith [(P.tile j).inclination_le, Real.pi_lt_four], ?_⟩
    intro l
    by_cases eq : (P.tile l).inclination = (P.tile i).inclination
    · exact Or.inl eq
    have ne : (P.tile j).inclination ≠ (P.tile i).inclination :=
      ne_of_gt ((lt_of_le_of_ne (lo l (Finset.mem_univ _)) (Ne.symm eq)).trans_le
        (hi l (Finset.mem_univ _)))
    have erase := Finset.card_erase_add_one (cover i)
    have one : (S.erase (P.tile i).inclination).card ≤ 1 := by omega
    exact Or.inr (Finset.card_le_one.mp one _ (Finset.mem_erase.mpr ⟨eq, cover l⟩)
      _ (Finset.mem_erase.mpr ⟨ne, cover j⟩))
  exact ⟨0, 0, le_rfl, le_rfl, zero_le_one, fun i => (h ⟨i⟩).elim⟩

theorem joint :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L) {r : ℝ},
      1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste →
      ∀ S : Finset ℝ, S.card ≤ 2 → (∀ i, (P.tile i).inclination ∈ S) →
      L ≤ C * P.waste ^ 2 ∧ r * L ≤ C * (P.waste + P.waste ^ 3 / L) := by
  obtain ⟨u, hu, D, hD, energy⟩ := refined
  obtain ⟨s, hs, J, hJ, count⟩ := height_of_energy hD
  obtain ⟨t, ht, H, hH, cost⟩ := shortfall hD
  let d := min u (min s t)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨B, hB, small⟩ := small_height dp
  let C := 1 + 1 / d + B + J + H
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro L k n P r hl side hr half he S size cover
  have lp := zero_lt_one.trans_le hl
  have ep := zero_lt_one.trans_le he
  have pos : 0 ≤ P.waste + P.waste ^ 3 / L := by positivity
  by_cases big : d * L ≤ P.waste ^ 3 / L
  · have le : L ≤ 1 / d * (P.waste ^ 3 / L) := by
      rw [one_div, le_inv_mul_iff₀ dp]
      exact big
    constructor
    · rcases le_total L P.waste with h | h
      · exact (h.trans (le_self_pow₀ he (by decide))).trans
          (le_mul_of_one_le_left (sq_nonneg _) (by unfold C; linarith [show 0 < 1/d by positivity]))
      have cut : P.waste ^ 3 / L ≤ P.waste ^ 2 :=
        (div_le_iff₀ lp).mpr (by linarith [mul_le_mul_of_nonneg_left h (sq_nonneg P.waste)])
      exact le.trans (mul_le_mul (by unfold C; linarith) cut (by positivity)
        (by unfold C; positivity))
    · exact (mul_le_of_le_one_left lp.le (by linarith : r ≤ 1)).trans
        (le.trans (mul_le_mul (by unfold C; linarith) (le_add_of_nonneg_left ep.le)
          (by positivity) (by unfold C; positivity)))
  obtain ⟨a, b, ha, ab, one, pair⟩ := two_values P size cover
  rcases le_total b (P.waste / (d * L)) with near | far
  · obtain ⟨x, y⟩ := small P hl side hr half he fun i =>
      ((pair i).elim (fun eq => eq.trans_le ab) Eq.le).trans near
    have bc : B ≤ C := by unfold C; linarith [show 0 < 1 / d by positivity]
    exact ⟨x.trans (mul_le_mul_of_nonneg_right bc (sq_nonneg _)),
      y.trans (mul_le_mul_of_nonneg_right bc pos)⟩
  have hb := (div_pos ep (mul_pos dp lp)).trans_le far
  have gap : P.waste / b ≤ d * L :=
    (div_le_iff₀ hb).mpr (by linarith only [(div_le_iff₀ (mul_pos dp lp)).mp far])
  have g {z : ℝ} (h : d ≤ z) := gap.trans (mul_le_mul_of_nonneg_right h lp.le)
  have low := energy P hl he ha hb one ab pair (g (min_le_left ..))
    ((not_le.mp big).le.trans (mul_le_mul_of_nonneg_right (min_le_left ..) lp.le))
  have x := count P hl side hr half he ha hb ab pair
    (g ((min_le_right ..).trans (min_le_left ..))) low
  have y := cost P hl side hr half he hb one pair
    (g ((min_le_right ..).trans (min_le_right ..))) low
  have inv : 0 < 1 / d := by positivity
  exact ⟨x.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)),
    y.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) pos)⟩

/-- The lower law below an integer allows both signs of both tilts. -/
theorem two_inclinations :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L r : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      L = k - r → 0 < r → r ≤ 1 / 2 → ∀ S : Finset ℝ, S.card ≤ 2 →
      (∀ i, (P.tile i).inclination ∈ S) →
      c * max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ)) ≤ P.waste := by
  obtain ⟨C, hC, both⟩ := joint
  obtain ⟨D, hD, powers⟩ := below_powers hC
  obtain ⟨a, ha, lower⟩ := minimumWaste_below_integer_three_eighths
  have grow : Tendsto (fun k : ℕ => a * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop)
  refine ⟨1 / D, by positivity, ?_⟩
  filter_upwards [lower, grow.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with k low large hk
  intro L r n P eq hr half S size cover
  have hl : 1 ≤ L := by linarith
  have w := low r hr half
  rw [← eq] at w
  have big := large.trans (w.trans (minimumWaste_le P (zero_le_one.trans hl)))
  obtain ⟨p, q⟩ := both P hl eq hr half big S size cover
  rw [one_div, inv_mul_le_iff₀ hD]
  exact powers hl eq hr half big p q

end SquarePacking.WastedSpace.NonintegerOptima
