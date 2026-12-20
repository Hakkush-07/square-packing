module

public import SquarePacking.WastedSpace.TwoOrientationBelow.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal moment of the least inclined tiles

The weight on each tile is the low-angle selector. In the integral, replace
it by a smooth function. The approximation cost is proportional to b²,
and the remaining cubic error on the selected tiles can be absorbed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TwoOrientationBelow

open Fourier

private theorem mono_cost {b t : ℝ} (ht : 0 ≤ t) (h : t ≤ b) (ψ : Point → ℂ) (p : Point) :
    tileDerivativeError 1 1 t ψ p ≤ tileDerivativeError 1 1 b ψ p := by
  unfold tileDerivativeError
  dsimp only
  have := ht.trans h
  gcongr

def term (q : UnitSquare) (b : ℝ) : ℂ :=
  (q.inclination ^ 2 * saturationBump (q.inclination / (b/2))) • centerMode q 1 1

private theorem per_tile (q : UnitSquare) {b : ℝ} (h1 : b ≤ 1 / 8)
    (cap : q.inclination ≤ b) {ψ : Point → ℂ} (cs : ContDiff ℝ 2 ψ) :
    let t := q.inclination
    let w := (saturationBump (t / (b/2)) : ℝ)
    ‖(∫ p in q.openTile, ψ p * planeMode 1 1 p) + term q b‖ ≤
      130 * b * (t ^ 2 * w) + 18 * b ^ 2 * (∫ p in q.openTile, ‖ψ p - (w : ℂ)‖) +
        ∫ p in q.openTile, tileDerivativeError 1 1 b ψ p := by
  intro t w
  have ht : 0 ≤ t := q.inclination_nonneg
  have hw : 0 ≤ w := saturationBump.nonneg
  have integ {F : Type} [NormedAddCommGroup F] {g : Point → F} (hg : Continuous g) :
      IntegrableOn g q.openTile :=
    (hg.continuousOn.integrableOn_compact q.isCompact_closedTile).mono_set
        q.openTile_subset_closedTile
  have cw : Continuous (fun p => ‖ψ p - (w : ℂ)‖) := (cs.continuous.sub continuous_const).norm
  let d := ∫ p in q.openTile, ‖ψ p - (w : ℂ)‖
  have hd : 0 ≤ d := integral_nonneg (fun _ => norm_nonneg _)
  have mass : (∫ p in q.openTile, ‖ψ p‖) ≤ d + w := by
    have h := integral_mono (integ cs.continuous.norm) ((integ cw).add
      (integ (g := fun _ => w) continuous_const)) (fun p => by
        change ‖ψ p‖ ≤ ‖ψ p - (w : ℂ)‖ + w
        simpa [Complex.norm_real,abs_of_nonneg hw] using norm_le_norm_sub_add (ψ p) (w : ℂ))
    simp only [Pi.add_apply] at h
    rw [integral_add (integ cw) (integ continuous_const)] at h
    simpa [d,setIntegral_const,measureReal_def] using h
  have dev : ‖(w : ℂ) - ∫ p in q.openTile, ψ p‖ ≤ d := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict q.openTile)
      (fun p => ψ p - (w : ℂ))
    rw [integral_sub (integ cs.continuous) (integ continuous_const)] at h
    rw [norm_sub_rev]
    simpa [d,setIntegral_const,measureReal_def] using h
  have tile := tile_mode_error_weighted q (m := 1) (n := 1) (M := 1)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num) (by simpa using cap.trans h1) cs
  simp only [Int.cast_one,abs_one,mul_one] at tile
  have hcost := setIntegral_mono_on (integ (continuous_tileDerivativeError 1 1 t cs))
    (integ (continuous_tileDerivativeError 1 1 b cs)) q.isOpen_openTile.measurableSet
    (fun p _ => mono_cost ht cap ψ p)
  let Z := ∫ p in q.openTile, ψ p
  have delta : ‖term q b - t ^ 2 • (centerMode q 1 1 * Z)‖ ≤ b ^ 2 * d := by
    rw [show term q b - t ^ 2 • (centerMode q 1 1 * Z) =
          t ^ 2 • (centerMode q 1 1 * ((w : ℂ) - Z)) by
        simp only [term,t,w,Complex.real_smul,Complex.ofReal_mul]; ring,
      norm_smul,Real.norm_of_nonneg (sq_nonneg t),norm_mul,centerMode,norm_planeMode,one_mul]
    exact mul_le_mul (pow_le_pow_left₀ ht cap 2) dev (norm_nonneg _) (sq_nonneg _)
  have q1 : 130 * t ^ 3 * d ≤ 17 * b ^ 2 * d := by
    have cub : 130 * t ^ 3 ≤ 17 * b ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (cap.trans h1) (sq_nonneg t)
      linarith only [h,pow_le_pow_left₀ ht cap 2, sq_nonneg t]
    exact mul_le_mul_of_nonneg_right cub hd
  have q2 := mul_le_mul_of_nonneg_right cap (mul_nonneg (sq_nonneg t) hw)
  let I := ∫ p in q.openTile, ψ p * planeMode 1 1 p
  have tri := norm_sub_le_norm_sub_add_norm_sub (I + term q b)
    (I + t ^ 2 • (centerMode q 1 1 * Z)) 0
  rw [sub_zero,sub_zero,add_sub_add_left_eq_sub] at tri
  have z := mul_le_mul_of_nonneg_left mass (show 0 ≤ 130 * t ^ 3 by positivity)
  dsimp only [t,Z,I,d] at *
  linarith only [tri,delta,tile,q1,q2,z,hcost]


/-- A unit-frequency bound with a separate cubic error for the selected
tiles. The constant does not depend on the inclination gap. -/
theorem moment_upper :
    ∃ K > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {θ b : ℝ},
      1 ≤ L → 1 ≤ P.waste → 0 < b → b ≤ 1 / 8 → (∀ i, (P.tile i).inclination ≤ b) →
      (∀ i, (P.tile i).inclination ≤ |θ| ∨ b ≤ (P.tile i).inclination) →
      ‖∑ i, term (P.tile i) b‖ ≤ 130*b*(θ^2*L^2) + K * P.waste := by
  obtain ⟨C,hC,mask⟩ := mask_bounds
  refine ⟨20*C,by positivity,?_⟩
  intro L n P θ b hl big hb h1 cap sep
  have lp := zero_le_one.trans hl
  have he := zero_le_one.trans big
  obtain ⟨ψ,cs,dev,cost,bg⟩ := mask P hl big hb (by linarith) cap
  let g (p) := tileDerivativeError 1 1 b ψ p
  let d (p) := ‖ψ p - (tileCutoff P.pinwheelCompletion (b/2) p : ℂ)‖ₑ
  let I (i) := ∫ p in (P.tile i).openTile, ψ p * planeMode 1 1 p
  let Z (i) := term (P.tile i) b
  have bound (i) : ‖I i + Z i‖ₑ ≤
      ENNReal.ofReal (130*b*θ^2) + ENNReal.ofReal (18*b^2) * (∫⁻ p in (P.tile i).openTile, d p) +
        ∫⁻ p in (P.tile i).openTile, ENNReal.ofReal (g p) := by
    let q := P.tile i
    let w := (saturationBump (q.inclination / (b/2)) : ℝ)
    have nn : 0 ≤ w := saturationBump.nonneg
    have q0 := q.inclination_nonneg
    have small : q.inclination ^ 2 * w ≤ θ ^ 2 := by
      rcases sep i with h | h
      · apply (mul_le_of_le_one_right (sq_nonneg _) (show w ≤ 1 from saturationBump.le_one)).trans
        simpa only [sq_abs] using pow_le_pow_left₀ q0 h 2
      · have z : w = 0 := by
          apply saturationBump.zero_of_le_dist
          change 2 ≤ dist _ 0
          rw [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg q0 (half_pos hb).le),
            le_div_iff₀ (half_pos hb)]
          exact (show 2 * (b/2) ≤ b by linarith).trans h
        rw [z,mul_zero]
        exact sq_nonneg _
    have eq : (∫⁻ p in q.openTile, d p) = ENNReal.ofReal
        (∫ p in q.openTile, ‖ψ p - (w : ℂ)‖) := by
      have cont : Continuous (fun p => ‖ψ p - (w : ℂ)‖) :=
        (cs.continuous.sub continuous_const).norm
      rw [ofReal_integral_eq_lintegral_ofReal
        ((cont.continuousOn.integrableOn_compact q.isCompact_closedTile).mono_set
          q.openTile_subset_closedTile) (ae_of_all _ fun _ => norm_nonneg _)]
      apply setLIntegral_congr_fun q.isOpen_openTile.measurableSet
      intro p hp
      unfold d tileCutoff
      rw [tileField_of_mem _ (P.pinwheelCompletion_disjoint lp lp) _ (i := Sum.inl i) hp]
      exact (ofReal_norm _).symm
    have cg : Continuous g := continuous_tileDerivativeError _ _ _ cs
    have hg : ∀ p, 0 ≤ g p := tileDerivativeError_nonneg zero_le_one zero_le_one hb.le ψ
    rw [← ofReal_norm,eq,← ofReal_integral_eq_lintegral_ofReal
      ((cg.continuousOn.integrableOn_compact q.isCompact_closedTile).mono_set
        q.openTile_subset_closedTile) (ae_of_all _ hg),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18*b^2),
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)),
      ← ENNReal.ofReal_add (by positivity) (integral_nonneg hg)]
    apply ENNReal.ofReal_le_ofReal
    exact (per_tile q h1 (cap i) cs).trans
      (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left small (by positivity)) _) _)
  have sum := (eNorm_sum_le Finset.univ (fun i => I i + Z i)).trans
    (Finset.sum_le_sum fun i _ => bound i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,← ENNReal.ofReal_nsmul,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at sum
  have sum_le (f : Point → ℝ≥0∞) :
      (∑ i, ∫⁻ p in (P.tile i).openTile, f p) ≤ ∫⁻ p, f p := by
    rw [← lintegral_biUnion_finset (fun i _ j _ hij => P.disjoint hij)
      (fun i _ => (P.tile i).isOpen_openTile.measurableSet)]
    exact setLIntegral_le_lintegral ..
  have area : (n : ℝ) ≤ L * L := by simpa using P.card_le_area lp lp
  have first := mul_le_mul_of_nonneg_right area (show 0 ≤ 130*b*θ^2 by positivity)
  have dd : ENNReal.ofReal (18*b^2) * (∑ i, ∫⁻ p in (P.tile i).openTile, d p) ≤
      ENNReal.ofReal (18*(C*P.waste)) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (18:ℝ)),mul_assoc,
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (18:ℝ))]
    exact mul_le_mul_right ((mul_le_mul_right (sum_le d) _).trans dev) _
  have both := sum.trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal first) dd)
    ((sum_le _).trans cost))
  have total := (eNorm_sub_le (a := (∑ i, I i) + ∑ i, Z i) (b := ∑ i, I i)).trans
    (add_le_add both bg)
  rw [add_sub_cancel_left,← ofReal_norm,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at total
  exact total.trans_eq (by ring)

end SquarePacking.WastedSpace.TwoOrientationBelow
