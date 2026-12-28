module

public import SquarePacking.WastedSpace.Transition.LineCost
public import SquarePacking.WastedSpace.Transition.Slits
import SquarePacking.WastedSpace.SharpWaste.Translations
public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
import Mathlib.Tactic.Linarith

/-! # Masked angular energy from the same unwrapped sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

variable {w : ℝ}

private theorem covered {f : Point → ℝ} {J K : ℝ → ℝ} {L : ℝ}
    (hw : 1 ≤ w) (Q : UnitSquare) {z : Point} (h : z ∈ Q.closedTile) (board : z ∈ rect L L)
    (onMask : 0 < mask J w Q.center.2 ∨ 0 < mask K w Q.center.1) :
    ENNReal.ofReal (f z) ≤ lineCost .horizontal f J L z + lineCost .vertical f K L z := by
  have pw : 0 < w := by linarith
  obtain ⟨⟨a,b⟩,c,d⟩ := disk_subset_box _ _ (Q.closedTile_subset_disk h)
  rcases onMask with m | m
  · apply le_add_right
    have mem : TransportDirection.horizontal.physical.symm z ∈ unwrapped J L ×ˢ Icc 0 L :=
      ⟨⟨board.2, mask_away J (y := z.2) pw m (abs_le.mpr ⟨by linarith,by linarith⟩)⟩, board.1⟩
    rw [lineCost, indicator_of_mem mem, LinearIsometryEquiv.apply_symm_apply]
  apply le_add_left
  have mem : TransportDirection.vertical.physical.symm z ∈ unwrapped K L ×ˢ Icc 0 L :=
    ⟨⟨board.1, mask_away K (y := z.1) pw m (abs_le.mpr ⟨by linarith,by linarith⟩)⟩, board.2⟩
  rw [lineCost, indicator_of_mem mem, LinearIsometryEquiv.apply_symm_apply]

theorem tile_energy :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r t : ℝ}, 0 ≤ r → 0 < t → t ≤ 1 / 2 →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) i z,
    z ∈ (P.tile i).closedTile → (P.tile i).inclination ≤ t →
    let f := gridPhaseSpeed P.pinwheelCompletion t
    ENNReal.ofReal ((P.tile i).inclination ^ 2) ≤ 2 * (ENNReal.ofReal (f z) +
      ENNReal.ofReal (C * t * wasteAt P.pinwheelCompletion z)) := by
  obtain ⟨C, hc, approx⟩ := exists_gridPhaseSpeed_secant_error
  refine ⟨C,hc,?_⟩
  intro k n r t hr ht hu P i z mem inc f
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have hi : (P.tile i).inclination ≤ Real.sqrt (t^2) := by
    rw [Real.sqrt_sq ht.le]
    exact inc
  have bound := approx P.pinwheelCompletion (P.pinwheelCompletion_disjoint hl hl)
    (sq_pos_of_pos ht) (by nlinarith : t ^ 2 ≤ 1 / 4) (.inl i) z mem hi
  rw [Real.sqrt_sq ht.le] at bound
  change |f z - (1 / Real.cos (P.tile i).inclination - 1)| ≤
    C * t * wasteAt P.pinwheelCompletion z at bound
  have sec := GridTile.sq_div_two_le_secant_sub_one (θ := (P.tile i).inclination)
    (by rw [abs_of_nonneg (P.tile i).inclination_nonneg]; linarith)
  apply le_trans (b := ENNReal.ofReal (2 * (f z + C * t * wasteAt P.pinwheelCompletion z)))
  · exact ENNReal.ofReal_le_ofReal (by linarith only [sec,(abs_le.mp bound).1])
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

/-- Integral control of both unwrapped regions pays for all the low
angles seen by either slit mask. The local error is charged only once. -/
theorem energy_of_lines :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r t w B : ℝ}, 0 ≤ r → 0 < t → t ≤ 1 / 2 → 1 ≤ w → 0 ≤ B →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) {J K : ℝ → ℝ}, Continuous J → Continuous K →
    let f := gridPhaseSpeed P.pinwheelCompletion t
    (∫⁻ z, lineCost .horizontal f J (k + r) z) ≤ 2 * ENNReal.ofReal B →
    (∫⁻ z, lineCost .vertical f K (k + r) z) ≤ 2 * ENNReal.ofReal B →
    maskedEnergy P t (mask J w) (mask K w) ≤ 2 * (4 * B + C * t * P.waste) := by
  obtain ⟨D, hd, localCost⟩ := tile_energy
  let A := (diskArea 10).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨D * A + 1, by positivity, ?_⟩
  intro k n r t w B hr ht hu hw hb P J K hj hk f h₁ h₂
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have hn := P.waste_nonneg hl hl
  have eq := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨ig, area⟩ := integral_wasteAt _ (eq.trans_ne ENNReal.ofReal_ne_top)
  rw [eq, ENNReal.toReal_ofReal hn] at area
  let g z := D * t * wasteAt P.pinwheelCompletion z
  let X := lineCost .horizontal f J (k + r)
  let Y := lineCost .vertical f K (k + r)
  let u (i : Fin n) := if (P.tile i).inclination < t ∧
      (0 < mask J w (P.tile i).center.2 ∨ 0 < mask K w (P.tile i).center.1)
    then (P.tile i).inclination ^ 2 else 0
  have nn (z) : 0 ≤ P.weightDensity u z :=
    Finset.sum_nonneg (fun i _ => indicator_nonneg (fun _ _ => by
      dsimp only [u]; split <;> positivity) z)
  have pointwise (z) : ENNReal.ofReal (P.weightDensity u z) ≤
      2 * (X z + Y z + ENNReal.ofReal (g z)) := by
    by_cases some : ∃ i, z ∈ (P.tile i).openTile
    · obtain ⟨i,hi⟩ := some
      rw [P.weightDensity_of_mem u hi]
      dsimp only [u]
      split
      next h =>
        have mem := (P.tile i).openTile_subset_closedTile hi
        exact (localCost hr ht hu P i z mem h.1.le).trans (mul_le_mul_right (add_le_add
          (covered hw (P.tile i) mem (P.contained i mem) h.2) le_rfl) _)
      · simp
    push Not at some
    rw [P.weightDensity_of_outside u some, ENNReal.ofReal_zero]
    exact bot_le
  have h := lintegral_mono (μ := volume) pointwise
  have cf : Continuous f :=
    (contDiff_gridPhaseSpeed _ (P.pinwheelCompletion_disjoint hl hl) ht.le).continuous
  have mx : Measurable X := lineCost_measurable _ cf hj _
  have my : Measurable Y := lineCost_measurable _ cf hk _
  have ng (z) : 0 ≤ g z := mul_nonneg (by positivity) (wasteAt_nonneg ..)
  have ga : (∫⁻ z, ENNReal.ofReal (g z)) = ENNReal.ofReal (∫ z, g z) :=
    (ofReal_integral_eq_lintegral_ofReal (f := g) (ig.const_mul _) (ae_of_all _ ng)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal (P.integrable_weightDensity u) (ae_of_all _ nn),
    P.integral_weightDensity, lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left (show Measurable (fun z => X z + Y z) from mx.add my),
    lintegral_add_left mx, ga] at h
  have b := h.trans (mul_le_mul_right (add_le_add (add_le_add h₁ h₂) (le_refl _)) _)
  have e : (∫ z, g z) = D * t * (A * P.waste) := by
    unfold g
    rw [integral_const_mul, area]
  rw [e, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
  apply b.trans
  linarith only [mul_nonneg ht.le hn]

end SquarePacking.WastedSpace.Transition
