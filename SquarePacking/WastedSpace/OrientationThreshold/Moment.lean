module

public import SquarePacking.WastedSpace.OrientationThreshold.Smoothing
public import SquarePacking.WastedSpace.GridThreshold.PhaseCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localizing angular energy with the diagonal Fourier coefficient
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open Fourier

private theorem mono_cost {b t : ℝ} (ht : 0 ≤ t) (h : t ≤ b) (ψ : Point → ℂ) (p : Point) :
    tileDerivativeError 1 1 t ψ p ≤ tileDerivativeError 1 1 b ψ p := by
  unfold tileDerivativeError
  dsimp only
  have := ht.trans h
  gcongr

def diagonal (q : UnitSquare) : ℂ :=
  q.inclination ^ 2 • (centerMode q 1 1 * target q)

/-- The centre response scales with the weight of the target. -/
theorem weighted_diagonal_tile (q : UnitSquare) (w : ℝ) {b : ℝ} (h1 : b ≤ 1 / 8)
    (cap : q.inclination ≤ b) {ψ : Point → ℂ} (cs : ContDiff ℝ 2 ψ) (unit : ∀ p, ‖ψ p‖ ≤ 1)
    {d : Point → ℝ≥0∞} (dev : ∀ p ∈ q.openTile,
      ‖ψ p - w • target q‖ₑ ≤ ENNReal.ofReal (32 * b) + d p) :
    ‖(∫ p in q.openTile, ψ p * planeMode 1 1 p) + w • diagonal q‖ₑ ≤
      ENNReal.ofReal (162*b*q.inclination^2) +
        ENNReal.ofReal (b ^ 2) * (∫⁻ p in q.openTile, d p) +
        ∫⁻ p in q.openTile, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p) := by
  let t := q.inclination
  have ht : 0 ≤ t := q.inclination_nonneg
  have hb := ht.trans cap
  have integ {F : Type} [NormedAddCommGroup F] {g : Point → F} (hg : Continuous g) :
      IntegrableOn g q.openTile :=
    (hg.continuousOn.integrableOn_compact q.isCompact_closedTile).mono_set
        q.openTile_subset_closedTile
  have mass : (∫ p in q.openTile, ‖ψ p‖) ≤ 1 := by
    have h := integral_mono (integ cs.continuous.norm)
      (integ (g := fun _ => 1) continuous_const) unit
    simpa [setIntegral_const,measureReal_def] using h
  let Z := ∫ p in q.openTile, ψ p
  have diff : ‖w • target q - Z‖ₑ ≤ ENNReal.ofReal (32*b) + ∫⁻ p in q.openTile, d p := by
    have h := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict q.openTile)
      (fun p => w • target q - ψ p)
    rw [integral_sub (integ continuous_const) (integ cs.continuous)] at h
    simp only [setIntegral_const,measureReal_def,UnitSquare.volume_openTile,ENNReal.toReal_one,
      one_smul] at h
    apply h.trans
    have z := setLIntegral_mono' (μ := volume) q.isOpen_openTile.measurableSet
      (fun p m => (eNorm_sub_rev _ _).le.trans (dev p m))
    simpa [lintegral_add_left measurable_const] using z
  have tile := tile_mode_error_weighted q (m := 1) (n := 1) (M := 1)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num) (by simpa using cap.trans h1) cs
  simp only [Int.cast_one,abs_one,mul_one] at tile
  have hcost := setIntegral_mono_on (integ (continuous_tileDerivativeError 1 1 t cs))
    (integ (continuous_tileDerivativeError 1 1 b cs)) q.isOpen_openTile.measurableSet
    (fun p _ => mono_cost ht cap ψ p)
  let g (p) := tileDerivativeError 1 1 b ψ p
  have cg : Continuous g := continuous_tileDerivativeError _ _ _ cs
  have hg : ∀ p, 0 ≤ g p := tileDerivativeError_nonneg zero_le_one zero_le_one hb ψ
  have first : 130*t^3*(∫ p in q.openTile, ‖ψ p‖) ≤ 130*b*t^2 := by
    apply (mul_le_of_le_one_right (by positivity) mass).trans
    linarith only [mul_le_mul_of_nonneg_right cap (sq_nonneg t)]
  let I := ∫ p in q.openTile, ψ p * planeMode 1 1 p
  let W := t ^ 2 • (centerMode q 1 1 * Z)
  have err : ‖I + W‖ₑ ≤ ENNReal.ofReal (130*b*t^2) +
      ∫⁻ p in q.openTile, ENNReal.ofReal (g p) := by
    rw [← ofReal_norm,← ofReal_integral_eq_lintegral_ofReal (integ cg) (ae_of_all _ hg),
      ← ENNReal.ofReal_add (by positivity) (integral_nonneg hg)]
    exact ENNReal.ofReal_le_ofReal (tile.trans (add_le_add first hcost))
  have delta : ‖w • diagonal q - W‖ₑ ≤ ENNReal.ofReal (32*b*t^2) +
      ENNReal.ofReal (b ^ 2) * (∫⁻ p in q.openTile, d p) := by
    rw [show w • diagonal q - W = t ^ 2 • (centerMode q 1 1 * (w • target q - Z)) by
        rw [mul_sub,smul_sub, mul_smul_comm, smul_comm, diagonal],← ofReal_norm,norm_smul,
      Real.norm_of_nonneg (sq_nonneg t),norm_mul,centerMode,norm_planeMode,one_mul,
      ENNReal.ofReal_mul (sq_nonneg _),ofReal_norm]
    apply (mul_le_mul_right diff _).trans
    rw [mul_add,← ENNReal.ofReal_mul (sq_nonneg _),mul_comm (t^2)]
    exact add_le_add le_rfl (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht cap 2)) _)
  have z := (eNorm_add_le (I + W) (w • diagonal q - W)).trans (add_le_add err delta)
  rw [add_add_sub_cancel,add_right_comm,← add_assoc,← ENNReal.ofReal_add
    (by positivity) (by positivity),show 130*b*t^2 + 32*b*t^2 = 162*b*t^2 by ring] at z
  exact z

open Classical in
theorem diagonal_positive (q : UnitSquare) :
    (if nearGridLine q then 0 else q.inclination ^ 2) ≤ 625 * (diagonal q).re := by
  let x := gridPhase (q.center.1 - 1 / 2)
  let y := gridPhase (q.center.2 - 1 / 2)
  have hx : ‖x‖ = 1 := norm_gridPhase _
  have hy : ‖y‖ = 1 := norm_gridPhase _
  have eq : centerMode q 1 1 * target q = (y * act y) * (x * act x) := by
    simp only [centerMode,planeMode,mode_int_eq_zpow,zpow_one,target]
    unfold x y
    ring
  rw [diagonal,eq,recover hy,recover hx,neg_mul_neg]
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n := 4),
    ← Complex.ofReal_div,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.real_smul,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  split
  · positivity
  · rename_i h
    have h1 : 2 / 5 ≤ ‖x-1‖ := phase_separation _ (fun z => h (Or.inl z))
    have h2 : 2 / 5 ≤ ‖y-1‖ := phase_separation _ (fun z => h (Or.inr z))
    have e := mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 2)
      (pow_le_pow_left₀ (by norm_num) h1 2) (sq_nonneg _) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg q.inclination)]

private theorem diagonal_lower {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a) (t : ℝ) :
    (∑ i ∈ exceptionalTiles P t, (P.tile i).inclination ^ 2) ≤
      625 * ‖∑ i, diagonal (P.tile i)‖ := by
  classical
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
  rw [Complex.re_sum,Finset.mul_sum,exceptionalTiles,Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  let q := P.tile i
  apply le_trans _ (diagonal_positive q)
  split
  · rename_i h
    simp [q,h.2]
  · split <;> positivity

/-- The board sum may use an outer cutoff v, provided it is identically
one wherever the centre weight w is nonzero. This keeps w to the first power. -/
theorem weighted_diagonal_sum {n : ℕ} {a b R H : ℝ} (P : Packing (Fin n) a a)
    (hb : 0 < b) (h1 : b ≤ 1 / 8) (hr : 0 ≤ R) (hh : 0 ≤ H)
    (w v : Fin n → ℝ) (unitv : ∀ i, v i ∈ Icc 0 1)
    (cover : ∀ i, w i ≠ 0 → v i = 1)
    (cap : ∀ i, v i ≠ 0 → (P.tile i).inclination ≤ b)
    {ψ : Point → ℂ} {d : Point → ℝ≥0∞} (cs : ContDiff ℝ 2 ψ) (unit : ∀ p, ‖ψ p‖ ≤ 1)
    (dev : ∀ i, (P.tile i).inclination ≤ b → ∀ p ∈ (P.tile i).openTile,
      ‖ψ p - w i • target (P.tile i)‖ₑ ≤ ENNReal.ofReal (32 * b) + d p)
    (loss : ENNReal.ofReal (b ^ 2) * (∫⁻ p, d p) ≤ ENNReal.ofReal R)
    (cost : (∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p)) ≤ ENNReal.ofReal R)
    (bg : ‖∑ i, v i • ∫ p in (P.tile i).openTile, ψ p * planeMode 1 1 p‖ₑ ≤
      ENNReal.ofReal H) :
    ‖∑ i, w i • diagonal (P.tile i)‖ ≤ 162*b*P.angularEnergy + 2*R + H := by
  have a0 : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let I (i) := v i • ∫ p in (P.tile i).openTile, ψ p * planeMode 1 1 p
  let Z (i) := w i • diagonal (P.tile i)
  have one (i) : ‖I i + Z i‖ₑ ≤ ENNReal.ofReal (162*b*(P.tile i).inclination^2) +
      ENNReal.ofReal (b ^ 2) * (∫⁻ p in (P.tile i).openTile, d p) +
      ∫⁻ p in (P.tile i).openTile, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p) := by
    have keep : v i • Z i = Z i := by
      by_cases h : w i = 0
      · simp [Z,h]
      rw [cover i h,one_smul]
    by_cases h : v i = 0
    · have hz : Z i = 0 := by rw [← keep,h,zero_smul]
      simp [I,h,hz]
    unfold I
    rw [← keep,← smul_add,← ofReal_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (unitv i).1]
    apply (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (unitv i).2)).trans
    rw [ofReal_norm]
    exact weighted_diagonal_tile (P.tile i) _ h1 (cap i h) cs unit (dev i (cap i h))
  have sum := (eNorm_sum_le Finset.univ (fun i => I i + Z i)).trans
    (Finset.sum_le_sum fun i _ => one i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum,
    ← Finset.mul_sum] at sum
  have sum_le (f : Point → ℝ≥0∞) :
      (∑ i, ∫⁻ p in (P.tile i).openTile, f p) ≤ ∫⁻ p, f p := by
    rw [← lintegral_biUnion_finset (fun i _ j _ hij => P.disjoint hij)
      (fun i _ => (P.tile i).isOpen_openTile.measurableSet)]
    exact setLIntegral_le_lintegral ..
  have both := sum.trans (add_le_add (add_le_add
    (le_refl (ENNReal.ofReal (162*b*P.angularEnergy)))
    ((mul_le_mul_right (sum_le d) _).trans loss)) ((sum_le _).trans cost))
  have total := (eNorm_sub_le (a := (∑ i, I i) + ∑ i, Z i) (b := ∑ i, I i)).trans
    (add_le_add both bg)
  change ‖_‖ₑ ≤ ENNReal.ofReal (162*b*P.angularEnergy) + ENNReal.ofReal R +
    ENNReal.ofReal R + ENNReal.ofReal H at total
  rw [add_sub_cancel_left,← ofReal_norm,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at total
  exact total.trans_eq (by ring)

/-- No factor of the side length is lost in the localization error. -/
theorem exceptional_budget :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ {n : ℕ} {a b : ℝ} (P : Packing (Fin n) a a),
      1 ≤ a → 1 ≤ P.waste → 0 < b → b ≤ δ → (∀ i, (P.tile i).inclination ≤ b) →
      ∀ t : ℝ, (∑ i ∈ exceptionalTiles P t, (P.tile i).inclination ^ 2) ≤
        K * budget P.waste P.angularEnergy b := by
  obtain ⟨C,hC,η,hη,sm⟩ := smoothed
  refine ⟨625*(162+3*C),by positivity,min η (1 / 8),lt_min hη (by norm_num),?_⟩
  intro n a b P hl big hb h cap t
  obtain ⟨bb,h1⟩ := le_min_iff.mp h
  have he := zero_le_one.trans big
  have a0 : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let R := budget P.waste P.angularEnergy b
  have hr : 0 ≤ R := by unfold R budget; positivity
  obtain ⟨ψ,d,cs,unit,dev,loss,cost,bg⟩ := sm P hl big hb bb cap
  have first : 162*b*P.angularEnergy ≤ 162*R := by
    unfold R budget
    linarith only [he,show 0 ≤ b^2*P.waste*(P.waste+P.angularEnergy) by positivity]
  have total := weighted_diagonal_sum P hb h1 (by positivity : 0 ≤ C*R)
    (by positivity : 0 ≤ C*R) (fun _ => 1) (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ _ => rfl) (fun i _ => cap i) cs unit (d := d)
    (fun i _ => by simpa only [one_smul] using dev i) loss cost (by simpa using bg)
  simp only [one_smul] at total
  apply (diagonal_lower P t).trans
  linarith only [total,first]

end SquarePacking.WastedSpace.OrientationThreshold
