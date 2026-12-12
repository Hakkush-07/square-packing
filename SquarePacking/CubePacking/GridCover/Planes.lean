module

public import SquarePacking.CubePacking.GridCover.WeightedSections

/-! # The five finite plane-weight tables

Heights are in hundredths and weights in ten-thousandths. A reflected weight
is added even at the middle plane. In the nearly horizontal test every
contributing height in a fixed residue class lies in a window of 101 possible
integer heights. Only the first residue can occur twice.
-/

@[expose] public section

namespace SquarePacking.CubePacking.GridPlanes

def lowerWeights : ℕ → List ℕ
  | 4 => [1156, 3008, 6434, 440, 2826, 1114, 3128]
  | 5 => [1791, 2534, 6247, 65, 2771, 1788, 5908, 13, 2462]
  | 6 => [1700, 3101, 5724, 5, 3388, 1702, 5381, 5, 4814, 814, 2382]
  | 7 => [1184, 4337, 4851, 113, 1494, 4172, 4558, 5, 4500, 1676, 4106, 1383, 1795]
  | 8 => [797, 5225, 4286, 288, 985, 4985, 4021, 116, 4225, 2240, 3665, 702, 4678, 1472, 1683]
  | _ => []

def lowerWeight (k p : ℕ) : ℕ :=
  let w := lowerWeights k
  if p = 75 then w[0]?.getD 0 else if p = 90 then w[1]?.getD 0
  else if 100 ≤ p ∧ p % 25 = 0 then w[(p - 100) / 25 + 2]?.getD 0 else 0

/-- Integer numerator of the weight at height `p / 100`. -/
def weight (k p : ℕ) : ℕ := lowerWeight k p + lowerWeight k (100 * k - p)

/-- Numerator of the mass budget at side `k`, after multiplying by the area `k²`. -/
def cost (k : ℕ) : ℕ := k ^ 2 * ∑ p ∈ Finset.range (100 * k + 1), weight k p

def phases : Finset ℕ := {0, 10, 25, 50, 75, 90}

def phaseMinimum (k t r : ℕ) : ℕ :=
  let p := t + 1 + (r + 100 - (t + 1) % 100) % 100
  if p = t + 1 then min (weight k p) (weight k (p + 100)) else weight k p

def phaseTotal (k t : ℕ) : ℕ := ∑ r ∈ phases, phaseMinimum k t r

/-- Every height of residue `r` in the verifier's open interval has at least
the computed minimum weight. The endpoint conventions are significant here. -/
theorem phaseMinimum_le_weight {k j p r : ℕ} (hr : p % 100 = r)
    (hl : j < 10 * p) (hu : 10 * p < j + 1003) :
    phaseMinimum k (j / 10) r ≤ weight k p := by
  let t := j / 10
  have hlo : t + 1 ≤ p := by dsimp [t]; omega
  have hhi : p ≤ t + 101 := by dsimp [t]; omega
  let q := t + 1 + (r + 100 - (t + 1) % 100) % 100
  have hcases : p = q ∨ (q = t + 1 ∧ p = q + 100) := by dsimp [q]; omega
  change (if q = t + 1 then min (weight k q) (weight k (q + 100)) else weight k q) ≤ _
  rcases hcases with h | ⟨h, h'⟩
  · rw [h]; split <;> first | exact min_le_left .. | rfl
  · rw [ite_eq_left h, h']; exact min_le_right ..

set_option maxRecDepth 10000 in
/-- The exact rational budgets have common denominator 10,000. -/
theorem costs : [4, 5, 6, 7, 8].map cost = [579392, 1178950, 2089152, 3349052, 5039104] := by
  decide +kernel

private def phaseLower (k : ℕ) : ℕ := [10598, 10480, 10397, 10229, 10107][k - 4]?.getD 0

set_option maxRecDepth 10000 in
private theorem check_phase_windows : ∀ i : Fin 5,
    let k := 4 + i.val
    ((List.range (50 * (k - 1) + 1)).all (fun t => decide (phaseLower k ≤ phaseTotal k t))) = true ∧
      1000 * 10000 ≤ 998 * phaseLower k := by decide +kernel

/-- The nearly horizontal branch has enough weight on every listed side, uniformly
over every thousandth-height bin in the reflected half-slab. -/
theorem phase_weight_bound {k j : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8) (hj : j ≤ 500 * (k - 1)) :
    1000 * 10000 ≤ 998 * phaseTotal k (j / 10) := by
  obtain ⟨h, h'⟩ := check_phase_windows ⟨k - 4, by omega⟩
  simp only [show 4 + (k - 4) = k by omega] at h h'
  have hi : j / 10 ∈ List.range (50 * (k - 1) + 1) := List.mem_range.mpr (by omega)
  exact h'.trans (Nat.mul_le_mul_left _ (of_decide_eq_true (List.all_eq_true.mp h _ hi)))

/-- First count ruled out by the five proposed weighted-plane certificates. -/
def firstCount (k : ℕ) : ℕ := [58, 118, 209, 335, 504][k - 4]?.getD 0

set_option maxRecDepth 10000 in
private theorem budgets_lt : ∀ i : Fin 5,
    let k := 4 + i.val
    cost k < 10000 * firstCount k := by decide +kernel

noncomputable section

open Set MeasureTheory

private theorem band_volume_axis {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    volume.real (sectionBand 1 0 0 s) = 1 := by
  have he : sectionBand 1 0 0 s = rect 1 1 := by
    ext p
    simp [sectionBand, mem_Icc, hs, show s - 1 ≤ 0 by linarith]
  rw [he, measureReal_def, Packing.volume_rect (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

/-- With a vertical edge, the proposed weights pay one on every closed unit
interval of possible heights, including intervals against the top or bottom wall. -/
theorem axis_band_mass {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8) {h : ℝ}
    (hh : 0 ≤ h) (htop : h + 1 ≤ k) :
    10000 ≤ ∑ p ∈ Finset.range (100 * k + 1),
      (weight k p : ℝ) * volume.real (sectionBand 1 0 0 (p / 100 - h)) := by
  let h₀ := min h ((k : ℝ) - 1 - h)
  have h₀nonneg : 0 ≤ h₀ := le_min hh (by linarith)
  have h₀half : 2 * h₀ ≤ (k : ℝ) - 1 := by
    linarith [min_le_left h ((k : ℝ) - 1 - h), min_le_right h ((k : ℝ) - 1 - h)]
  let t := ⌊100 * h₀⌋₊
  have hlo : (t : ℝ) ≤ 100 * h₀ := Nat.floor_le (by positivity)
  have hhi : 100 * h₀ < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : t ≤ 50 * (k - 1) := by
    have h : (t : ℝ) ≤ (50 : ℝ) * ↑(k - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
    exact_mod_cast h
  have paid := phase_weight_bound (j := 10 * t) hk hk' (by omega)
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 10)] at paid
  have enough : 10000 ≤ phaseTotal k t := by omega
  let p (r : ℕ) := t + 1 + (r + 100 - (t + 1) % 100) % 100
  let q (r : ℕ) := if h ≤ (k : ℝ) - 1 - h then p r else 100 * k - p r
  have p_bounds (r : ℕ) : h₀ ≤ (p r : ℝ) / 100 ∧ (p r : ℝ) / 100 ≤ h₀ + 1 := by
    have hl : t + 1 ≤ p r := by dsimp [p]; omega
    have hu : p r ≤ t + 100 := by dsimp [p]; omega
    have h₁ : (t : ℝ) + 1 ≤ p r := by exact_mod_cast hl
    have h₂ : (p r : ℝ) ≤ t + 100 := by exact_mod_cast hu
    constructor <;> linarith
  have hpTop (r) : p r ≤ 100 * k := by
    have hl := (p_bounds r).2
    have hpos := Nat.cast_nonneg (α := ℝ) k
    have h' : (p r : ℝ) ≤ 100 * k := by linarith
    exact_mod_cast h'
  have hqTop (r) : q r ≤ 100 * k := by dsimp [q]; split <;> first | exact hpTop _ | omega
  have hq (r) : h ≤ (q r : ℝ) / 100 ∧ (q r : ℝ) / 100 ≤ h + 1 := by
    have h := p_bounds r
    dsimp only [q]; split <;> rename_i hc
    · simpa only [h₀, min_eq_left hc] using h
    · rw [Nat.cast_sub (hpTop _), Nat.cast_mul, Nat.cast_ofNat]
      simp only [h₀, min_eq_right (le_of_not_ge hc)] at h
      constructor <;> linarith
  have hwt (r) : weight k (q r) = weight k (p r) := by
    dsimp only [q]; split
    · rfl
    · simp only [weight, Nat.sub_sub_self (hpTop r), Nat.add_comm]
  have lt100 {r} (hr : r ∈ phases) : r < 100 := by simp [phases] at hr; omega
  have inj : Set.InjOn q ↑phases := by
    intro i hi j hj eq
    have h₁ := lt100 hi
    have h₂ := lt100 hj
    have hab : p i = p j := by
      dsimp [q] at eq; split at eq
      · exact eq
      · have := hpTop i; have := hpTop j; omega
    dsimp [p] at hab; omega
  let f (v : ℕ) := (weight k v : ℝ) *
    volume.real (sectionBand 1 0 0 (v / 100 - h))
  have hf (r) : (phaseMinimum k t r : ℝ) ≤ f (q r) := by
    dsimp only [f]
    rw [band_volume_axis (by linarith [(hq r).1]) (by linarith [(hq r).2]), mul_one, hwt]
    exact_mod_cast (show phaseMinimum k t r ≤ weight k (p r) by
      dsimp [phaseMinimum, p]; split <;> first | exact min_le_left .. | rfl)
  calc
    (10000 : ℝ) ≤ ↑(phaseTotal k t) := by exact_mod_cast enough
    _ ≤ ∑ v ∈ phases.image q, f v := by
      rw [Finset.sum_image inj]
      dsimp only [phaseTotal]; push_cast
      exact Finset.sum_le_sum fun r _ => hf r
    _ ≤ ∑ v ∈ Finset.range (100 * k + 1), f v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hqTop r))
      · exact fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- For each table the remaining obligation is the scalar band inequality at
nonvertical orientations. Discharging it proves every count in that row. -/
theorem minimumSide_eq_of_tilted_bands {k n : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    (hn : firstCount k ≤ n) (hmax : n ≤ k ^ 3)
    (tilted : ∀ a b c h : ℝ, 0 ≤ c → 0 < b → c ≤ b → b ≤ a → a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      0 ≤ h → h + a + b + c ≤ k →
      10000 * a ≤ ∑ p ∈ Finset.range (100 * k + 1),
        (weight k p : ℝ) * volume.real (sectionBand a b c (p / 100 - h))) :
    minimumSide n = k := by
  let z (p : Fin (100 * k + 1)) : ℝ := p.val / 100
  let w (p : Fin (100 * k + 1)) : ℝ := weight k p.val / 10000
  have hcost := budgets_lt ⟨k - 4, by omega⟩
  simp only [show 4 + (k - 4) = k by omega] at hcost
  have hbudget : (k : ℝ) ^ 2 * (∑ p ∈ Finset.range (100 * k + 1), (weight k p : ℝ)) <
      10000 * n := by exact_mod_cast hcost.trans_le (Nat.mul_le_mul_left _ hn)
  apply minimumSide_eq_of_weighted_sections (by omega) hmax z w (fun p => by dsimp [w]; positivity)
  · dsimp only [w]; rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun p => (weight k p : ℝ)),
      ← mul_div_assoc,
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 10000)]
    linarith
  intro q hq
  apply q.one_le_weighted_sections_of_bands hq
  intro a b c h hc hcb hba hu hh ht
  have bound : 10000 * a ≤ ∑ p ∈ Finset.range (100 * k + 1),
      (weight k p : ℝ) * volume.real (sectionBand a b c (p / 100 - h)) := by
    rcases eq_or_lt_of_le (hc.trans hcb) with he | hb
    · have hc' : c = 0 := by linarith
      have ha' : a = 1 := by nlinarith [sq_nonneg (a - 1)]
      subst a; subst b; subst c
      simpa using axis_band_mass hk hk' hh (by linarith : h + 1 ≤ k)
    · exact tilted a b c h hc hb hcb hba hu hh ht
  dsimp only [w, z]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun p => (weight k p : ℝ) *
      volume.real (sectionBand a b c (p / 100 - h))), le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
  linarith

/-- An exact finite rational sum certifies the entire box of real parameters.
The height and first direction cosine enter through the two cut endpoints. -/
theorem band_mass_of_box {k : ℕ} {a b c h : ℝ} {aLo aHi bLo bHi cLo cHi hLo hHi : ℚ}
    (hb : 0 ≤ bLo) (hc : 0 ≤ cLo) (ha₀ : (aLo : ℝ) ≤ a) (ha₁ : a ≤ aHi)
    (hb₀ : (bLo : ℝ) ≤ b) (hb₁ : b ≤ bHi) (hc₀ : (cLo : ℝ) ≤ c) (hc₁ : c ≤ cHi)
    (hh₀ : (hLo : ℝ) ≤ h) (hh₁ : h ≤ hHi)
    (test : 10000 * aHi ≤ ∑ p ∈ Finset.range (100 * k + 1), (weight k p : ℚ) *
      rationalBandLower bLo bHi cLo cHi (p / 100 - hHi) (p / 100 - hLo - aLo)) :
    10000 * a ≤ ∑ p ∈ Finset.range (100 * k + 1),
      (weight k p : ℝ) * volume.real (sectionBand a b c (p / 100 - h)) := by
  let f (p : ℕ) : ℚ :=
    rationalBandLower bLo bHi cLo cHi (p / 100 - hHi) (p / 100 - hLo - aLo)
  have ht : (10000 : ℝ) * aHi ≤ ∑ p ∈ Finset.range (100 * k + 1), (weight k p : ℝ) * (f p : ℝ) := by
    exact_mod_cast test
  refine (mul_le_mul_of_nonneg_left ha₁ (by norm_num : (0 : ℝ) ≤ 10000)).trans (ht.trans ?_)
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply rationalBandLower_le_sectionBand hb hc hb₀ hb₁ hc₀ hc₁
  · push_cast; linarith only [hh₁]
  · push_cast; linarith only [hh₀, ha₀]

end
end SquarePacking.CubePacking.GridPlanes
