module

public import SquarePacking.HypercubePacking.Product
public import Mathlib.Analysis.Subadditive

/-! # Exponential growth rates in the dimension

Products make packing counts supermultiplicative. Fekete's lemma thus gives
a limit for their `d`th roots. At side two the strict growth rate equals one
exactly when two cubes require side two in every positive dimension.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SquarePacking.HypercubePacking

private theorem growth_rate (N : ℕ → ℕ) {s : ℝ} (hs : 1 ≤ s)
    (positive : ∀ d, 0 < d → 1 ≤ N d) (volume : ∀ d, 0 < d → (N d : ℝ) ≤ s ^ d)
    (prod : ∀ d e, 0 < d → 0 < e → N d * N e ≤ N (d + e)) :
    ∃ ρ ∈ Icc 1 s, Tendsto (fun d : ℕ => (N d : ℝ) ^ (d : ℝ)⁻¹) atTop (𝓝 ρ) ∧
      ∀ d : ℕ, 0 < d → (N d : ℝ) ^ (d : ℝ)⁻¹ ≤ ρ := by
  let g (n : ℕ) : ℝ := if n = 0 then 1 else N n
  let u (n : ℕ) : ℝ := -Real.log (g n)
  have hg (n : ℕ) : 1 ≤ g n := by
    by_cases h : n = 0
    · simp [g, h]
    · simpa [g, h] using (show (1 : ℝ) ≤ N n by exact_mod_cast positive n (Nat.pos_of_ne_zero h))
  have hgpos (n : ℕ) := zero_lt_one.trans_le (hg n)
  have hsub : Subadditive u := by
    intro d e
    rcases eq_or_ne d 0 with rfl | hd
    · simp [u, g]
    rcases eq_or_ne e 0 with rfl | he
    · simp [u, g]
    have h : g d * g e ≤ g (d+e) := by
      simp only [g, hd, he, Nat.add_eq_zero_iff, and_self, ite_false]
      exact_mod_cast prod d e (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)
    have hlog := Real.log_le_log (mul_pos (hgpos d) (hgpos e)) h
    rw [Real.log_mul (hgpos d).ne' (hgpos e).ne'] at hlog
    dsimp [u]; linarith
  have hbound : BddBelow (range fun d : ℕ => u d / d) := by
    refine ⟨-Real.log s, ?_⟩
    rintro _ ⟨d, rfl⟩
    rcases eq_or_ne d 0 with rfl | hd
    · simp [Real.log_nonneg hs]
    have hvol : g d ≤ s ^ d := by simpa [g, hd] using volume d (Nat.pos_of_ne_zero hd)
    have hlog := Real.log_le_log (hgpos d) hvol
    rw [Real.log_pow] at hlog
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).mpr
    dsimp [u]; linarith
  let ρ := Real.exp (-hsub.lim)
  have hlim : Tendsto (fun d : ℕ => (N d : ℝ) ^ (d : ℝ)⁻¹) atTop (𝓝 ρ) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp (hsub.tendsto_lim hbound).neg).congr'
    filter_upwards [eventually_ne_atTop 0] with d hd
    have hp : 0 < (N d : ℝ) := by simpa [g, hd] using hgpos d
    simp [u, g, hd, Real.rpow_def_of_pos hp, div_eq_mul_inv]
  have upper (d : ℕ) (hd : 0 < d) : (N d : ℝ) ^ (d : ℝ)⁻¹ ≤ s := by
    have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (volume d hd)
      (inv_nonneg.mpr (Nat.cast_nonneg d))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hs), mul_inv_cancel₀ hd',
      Real.rpow_one] at h
  have lower (d : ℕ) (hd : 0 < d) : 1 ≤ (N d : ℝ) ^ (d : ℝ)⁻¹ :=
    Real.one_le_rpow (by exact_mod_cast positive d hd) (inv_nonneg.mpr (Nat.cast_nonneg d))
  refine ⟨ρ, ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun d => ?_),
    le_of_tendsto hlim ((eventually_gt_atTop 0).mono upper)⟩, hlim, ?_⟩
  · rcases eq_or_ne d 0 with rfl | hd
    · simp
    · exact lower d (Nat.pos_of_ne_zero hd)
  · intro d hd
    have h := hsub.lim_le_div hbound hd.ne'
    have hp : 0 < (N d : ℝ) := by simpa [g, hd.ne'] using hgpos d
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    simpa [u, g, hd.ne', div_eq_mul_inv] using neg_le_neg h

private theorem one_le_strict_count (d k : ℕ) (hd : 0 < d) (hk : 2 ≤ k) :
    1 ≤ strictPackingNumber d k := by
  let : NeZero d := ⟨hd.ne'⟩
  have hs : minimumSide d 1 < (k : ℝ) := by
    rw [← one_pow d, minimumSide_pow]
    exact_mod_cast (show 1 < k by omega)
  exact Nat.le_findGreatest (one_le_pow₀ (by omega : 1 ≤ k)) hs

/-- At any fixed integer side the strict counts have a growth rate; each individual
dimension gives a lower bound on the limit. -/
theorem strictPackingNumber_growth_rate {k : ℕ} (hk : 2 ≤ k) :
    ∃ ρ ∈ Icc (1 : ℝ) k,
      Tendsto (fun d : ℕ => (strictPackingNumber d k : ℝ) ^ (d : ℝ)⁻¹) atTop (𝓝 ρ) ∧
        ∀ d : ℕ, 0 < d → (strictPackingNumber d k : ℝ) ^ (d : ℝ)⁻¹ ≤ ρ := by
  apply growth_rate _ (by exact_mod_cast (show 1 ≤ k by omega))
    (fun d hd => one_le_strict_count d k hd hk)
  · intro d _; exact_mod_cast strictPackingNumber_le_pow d k
  · intro d e hd he
    let : NeZero d := ⟨hd.ne'⟩
    let : NeZero e := ⟨he.ne'⟩
    exact strictPackingNumber_product_le d e (by omega)

/-- The growth rate below two equals one precisely when no positive dimension
admits two tiles in a container of side strictly below two. -/
theorem growth_rate_below_two :
    ∃ ρ ∈ Icc (1 : ℝ) 2,
      Tendsto (fun d : ℕ => (strictPackingNumber d 2 : ℝ) ^ (d : ℝ)⁻¹) atTop (𝓝 ρ) ∧
        (ρ = 1 ↔ ∀ d : ℕ, 0 < d → minimumSide d 2 = 2) := by
  obtain ⟨ρ, hρ, hlim, hdim⟩ := strictPackingNumber_growth_rate (k := 2) (by decide)
  refine ⟨ρ, by simpa using hρ, hlim, ?_⟩
  have eqSide (d : ℕ) (hd : 0 < d) : minimumSide d 2 = 2 ↔ strictPackingNumber d 2 < 2 := by
    let : NeZero d := ⟨hd.ne'⟩
    exact minimumSide_eq_integer_iff (k := 2) (by decide) (Nat.le_pow hd)
  constructor
  · rintro rfl d hd
    apply (eqSide d hd).mpr
    by_contra! h
    have hgt : (1 : ℝ) < strictPackingNumber d 2 := by exact_mod_cast (show 1 < _ from h)
    exact (hdim d hd).not_gt (Real.one_lt_rpow hgt (inv_pos.mpr (Nat.cast_pos.mpr hd)))
  · intro h
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    have h₁ := (eqSide d hd).mp (h d hd)
    have h₂ := one_le_strict_count d 2 hd (by decide)
    simp [show strictPackingNumber d 2 = 1 by omega]

/-- At a fixed real side at least one, the `d`th roots of the optimal counts converge. -/
theorem packingNumber_growth_rate {x : ℝ} (hx : 1 ≤ x) :
    ∃ ρ ∈ Icc (1 : ℝ) x,
      Tendsto (fun d : ℕ => (packingNumber d x : ℝ) ^ (d : ℝ)⁻¹) atTop (𝓝 ρ) ∧
        ∀ d : ℕ, 0 < d → (packingNumber d x : ℝ) ^ (d : ℝ)⁻¹ ≤ ρ := by
  have xpos := zero_le_one.trans hx
  apply growth_rate _ hx
  · intro d _
    let P := integerGrid d 1
    let Q : Packing d (Fin d → Fin 1) x :=
      { P with
        contained := by
          intro i
          exact (P.contained i).trans (Icc_subset_Icc le_rfl fun _ => by simpa using hx) }
    simpa using Q.card_le_packingNumber xpos
  · intro d _
    obtain ⟨P⟩ := packingNumber_attained d x
    simpa using P.card_le_volume xpos
  · exact fun d e _ _ => packingNumber_product_le d e xpos

end SquarePacking.HypercubePacking
