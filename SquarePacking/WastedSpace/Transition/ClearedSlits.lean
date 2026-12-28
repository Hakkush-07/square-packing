module

public import SquarePacking.WastedSpace.Transition.WallMasks
import Mathlib.Tactic.Linarith

/-! # Slit reserve on the critical scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter

/-- The two unwrapped populations give a single measurable reserve of
holes, with enough clearance for the long contacts. This estimate has no
span or angular selection hypothesis. The fractions use the actual
squared inclinations, independently of the incoming sections. -/
theorem cleared_slits {M ε : ℝ} (hm : 1 ≤ M) (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r ≤ 1 / 4 →
    k * r ≤ M * (k : ℝ) ^ (3 / 5 : ℝ) →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    let μ := 1 / (k : ℝ) ^ (29 / 120 : ℝ)
    let R := 100 * (k : ℝ) ^ (3 / 40 : ℝ)
    let S := slitReserve P
    MeasurableSet S ∧
      (∀ z ∈ S, z ∈ P.uncovered ∩ AboveInt.slitSet r ∧ clear P μ R z) ∧
      AboveInt.nonSlitWaste P r ≤ P.waste - volume.real S ∧
      r * k * (2 - (fraction P .horizontal + fraction P .vertical)) ≤
        volume.real S + ε * (k : ℝ) ^ (3 / 5 : ℝ) := by
  obtain ⟨D,C,pd,pc,charge⟩ := reserve_bound
  obtain ⟨A,pa,err⟩ := errors hm pc pd
  let σ := min 1 (ε / A)
  have ps : 0 < σ := by unfold σ; positivity
  have hσ : σ ≤ 1 := min_le_left ..
  have small : A * σ ≤ ε := (le_div_iff₀' pa).mp (min_le_right ..)
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, growth.eventually (eventually_ge_atTop (1 / σ)),
    small_masks hm ps, clearance_scale (M := M) ps] with k hk large masks clearance
  intro n r hr hu size P waste μ R S
  let E := (k : ℝ) ^ (3 / 5 : ℝ)
  let x := (k : ℝ) ^ (1 / 15 : ℝ)
  let t := 1 / x ^ 5
  let w := x ^ 10
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ep : 0 < E := by unfold E; positivity
  have xp : 0 < x := by unfold x; positivity
  have wp : 0 < w := by unfold w; positivity
  have pt : 0 < t := by unfold t; positivity
  have pm : 0 < μ := by unfold μ; positivity
  have nr : 0 ≤ R := by unfold R; positivity
  obtain ⟨s,hs,u,us,h⟩ := masks hr hu size P waste
  let J := profile P .horizontal t s
  let K := profile P .vertical t u
  have mj := mask_regular J wp
  have mk := mask_regular K wp
  have dn : 0 ≤ w⁻¹ := by positivity
  have hi : r ≤ 1 / 2 := by linarith
  obtain ⟨sep,cost⟩ := clearance hr size
  have a := charge hr hi dn pt sep nr mj mk P
  have b := err hk hr hi size ep ps hσ ((div_le_iff₀' ps).mp large) dn pt pm P waste (h cost)
  have a₀ := mask_regular (profile P .horizontal t 0) wp
  have b₀ := mask_regular (profile P .vertical t 0) wp
  refine ⟨reserve_measurable P t μ R a₀ b₀ dn, fun _ hz => reserve_clear hz,
    outside P t μ R a₀ b₀ dn hr, ?_⟩
  have sub : reserve P t μ R (mask J w) (mask K w) ⊆ S :=
    reserve_mono P t μ R (wall_mask P .horizontal hr pt wp hs.le)
      (wall_mask P .vertical hr pt wp us.le)
  have fin := (P.volume_uncovered (by positivity)).trans_ne ENNReal.ofReal_ne_top
  have keep := measureReal_mono sub
    (ne_top_of_le_ne_top fin (measure_mono (show S ⊆ P.uncovered from fun _ hz => hz.1.1.1)))
  apply le_trans _ (add_le_add keep le_rfl)
  dsimp only [J, K, t, w, μ, R, x, E] at *
  linarith only [a, b, mul_le_mul_of_nonneg_right small ep.le]

/-- An excess of tiles on the waste scale requires a positive proportion
of wrapped lines. There is no waste hypothesis on the packing. -/
theorem excess_bound {M ε : ℝ} (hm : 1 ≤ M) (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r ≤ 1 / 4 →
    k * r ≤ M * (k : ℝ) ^ (3 / 5 : ℝ) →
    ∀ P : Packing (Fin n) (k + r) (k + r),
    (n : ℝ) - (k : ℝ) ^ 2 ≤
      r * k * (fraction P .horizontal + fraction P .vertical) + r ^ 2 +
        ε * (k : ℝ) ^ (3 / 5 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, cleared_slits hm pe] with k hk slits
  intro n r hr hu size P
  rcases le_or_gt n (k ^ 2) with le | extra
  · have hl : 0 < (k : ℝ) + r := add_pos_of_pos_of_nonneg (by exact_mod_cast hk) hr
    have h := (fraction_bounds P .horizontal hl).1.1
    have v := (fraction_bounds P .vertical hl).1.1
    have small : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast le
    exact (sub_nonpos.mpr small).trans (by positivity)
  have w := competitive hk hr (by linarith) size extra P
  obtain ⟨_,_,ext,b⟩ := slits hr hu size P w
  have nn : 0 ≤ AboveInt.nonSlitWaste P r := measureReal_nonneg
  simp only [Packing.waste, Fintype.card_fin] at ext
  linarith only [ext,b,nn]

end SquarePacking.WastedSpace.Transition
